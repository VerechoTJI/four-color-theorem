import Lean
import Lean.Replay

/-!
# Transitive dependency audit and optional kernel replay

Run after building the project, with `lake env lean --run Verify.lean`.
Add `--replay` to recheck the selected declarations in an empty kernel
environment. This program reads compiled constants without running the
elaborators or the certificate generator. It uses the same Lean kernel.
For an independent replay of a complete subproof, use either
`--cases FIRST LAST` or `--arity K`. Each starts with an empty environment
and only loads the requested modules to find the proof terms.
-/

open Lean
namespace ProofAudit

abbrev Table := Std.HashMap Name ConstantInfo

/-- Follow both types and bodies, including opaque definitions and mutual
inductive blocks. Use the kernel environment, not elaborator metadata. -/
def collect (env : Kernel.Environment) (roots : Array Name) (start : Table := {})
    (skip : NameSet := {}) :
    IO Table := do
  let mut found := start
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if found.contains n || skip.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    found := found.insert n ci
    for ref in ci.getUsedConstantsAsSet do
      if !found.contains ref then todo := todo.push ref
    if let .inductInfo info := ci then
      for sibling in info.all do
        if !found.contains sibling then todo := todo.push sibling
  return found

def require (t : Table) (n : Name) : IO Unit := do
  unless t.contains n do throw <| IO.userError s!"missing proof dependency {n}"

def checkAxioms (t : Table) : IO Unit := do
  let mut used := #[]
  for (n,ci) in t do
    if ci.isPartial || ci.isUnsafe then
      throw <| IO.userError s!"unexpected partial or unsafe constant {n}"
    if let .axiomInfo _ := ci then
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
      used := used.push n
  IO.println s!"Checked {t.size} constants. Axioms: {used.qsort Name.lt}"

def verifyCore (t : Table) : IO Unit := do
  for n in #[`FourColorStudy.IsPlaneEmbeddable, `FourColorStudy.PlaneDrawing,
      `FourColorStudy.colorable_four_iff, `FourColorTheorem.finite_graph_of_checks,
      `FourColor.RealPlane.discretize_to_hypermap,
      `FourColorTheorem.reduce_drawing, `FourColorTheorem.positive_partition_of_checks,
      `FourColorTheorem.edge_time_of_checks, `FourColorTheorem.time_of_coloring,
      `FourColorTheorem.read_edges, `FourColorTheorem.edge_time_iff,
      `FourColorTheorem.time_pos_iff_width, `FourColorTheorem.edgePole_width,
      `FourColorTheorem.ATG.liftPole_width, `FourColorTheorem.ATG.lifts_eq,
      `OAI.NumberTheory.Transcendence.Tensor.Layout.sum_factor,
      `FourColorTheorem.partition_iff, `FourColorTheorem.ATG.contract_eq,
      `FourColorTheorem.ATG.kernel_eq, `FourColorTheorem.ATG.local_product,
      `OAI.NumberTheory.Transcendence.Tensor.Layout.separate,
      `FourColor.Hypermap.Patch.colorable_patch, `FourColorTheorem.ATG.amalgamate,
      `OAI.NumberTheory.Transcendence.Tensor.Layout.glue,
      `FourColorTheorem.no_minimal, `FourColorTheorem.impossible_at_twelve,
      `FourColorTheorem.after_exclusions, `FourColorTheorem.remaining_faces,
      `FourColorTheorem.capacity_of_width, `FourColorTheorem.dominate_profile,
      `FourColorTheorem.sacWidth_cell, `FourColorTheorem.sacWidth_mono,
      `FourColorTheorem.sacWidth_strict,
      `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.strictMono_width,
      `FourColorTheorem.TimeBands.ledger_width, `FourColor.dscore1_le_five,
      `FourColorTheorem.total_width, `FourColorTheorem.balance_eq,
      `FourColorTheorem.TimeBands.hasLevel,
      `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Cell.pole,
      `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Cell.mass] do
    require t n
    IO.println s!"Used {n}"
  for n in #[`FourColor.Hypermap.posz_dscore, `FourColor.Hypermap.dscore_roots,
      `FourColor.unavoidability, `FourColor.four_colorable_of_card_lt,
      `FourColor.four_color_hypermap_of_reducibility,
      `FourColor.RealPlane.four_color_of_reducibility, `FourColor.RealPlane.four_color,
      `FourColorStudy.graphFourColorStatement, `FourColorTheorem.compactness_of_drawings,
      `FourColor.RealPlane.compactness_extension, `sorryAx] do
    if t.contains n then throw <| IO.userError s!"unwanted dependency {n}"

def caseDigits (i : Nat) : String :=
  if i < 10 then s!"00{i}" else if i < 100 then s!"0{i}" else toString i

def caseName (i : Nat) : Name := .str `FourColor s!"cf{caseDigits i}_reducible"
def arityName (i : Nat) : Name := .str `FourColor s!"exclude{i}"

def requireTheorem (t : Table) (n : Name) : IO Unit := do
  let some (.thmInfo _) := t[n]? | throw <| IO.userError s!"expected a proof of {n}"
  pure ()

def verifyCases (t : Table) : IO Unit := do
  requireTheorem t `FourColorTheorem.localChecks
  requireTheorem t `FourColor.theReducibility
  for i in [1:634] do
    requireTheorem t (caseName i)
  for i in [5:12] do requireTheorem t (arityName i)
  IO.println "Found all 633 reducibility proofs and all 7 arity exclusions."

/-- Recheck in one empty kernel, reporting progress after each group.
Only previously replayed declarations are in scope for a later group.
The groups are a traversal order, not a list of trusted imports. -/
def kernelReplay (env : Kernel.Environment) (t : Table)
    (groups : Array (String × Array Name)) : IO Kernel.Environment := do
  -- Include every remaining dependency, regardless of traversal order.
  let groups := groups.push ("Remaining declarations", t.toList.toArray.map Prod.fst)
  let mut state := (← mkEmptyEnvironment 0).toKernelEnv
  let mut seen : NameSet := {}
  let mut total := 0
  let start ← IO.monoMsNow
  for (label, roots) in groups do
    let batch ← collect env roots {} seen
    for (n, _) in batch do
      require t n
      seen := seen.insert n
    state ← state.replay batch
    for (n, original) in batch do
      let some checked := state.find? n | throw <| IO.userError s!"not replayed: {n}"
      unless checked.type == original.type && checked.levelParams == original.levelParams do
        throw <| IO.userError s!"replay changed the type of {n}"
    total := total + batch.size
    IO.println s!"Kernel: {label}, checked {total}/{t.size} declarations ({((← IO.monoMsNow) - start)/1000}s)"
    (← IO.getStdout).flush
  unless total == t.size do throw <| IO.userError "replay coverage mismatch"
  return state

def replayStages (env : Kernel.Environment) (t : Table) (framework : Bool) :
    IO Kernel.Environment := do
  let mut groups : Array (String × Array Name) := #[
    ("ATG", #[`FourColorTheorem.partition_iff, `FourColorTheorem.ATG.amalgamate]),
    ("SAC", #[`FourColorTheorem.sacWidth_mono, `FourColorTheorem.sacWidth_cell,
      `FourColorTheorem.capacity_of_width]),
    ("Edge assignments", #[`FourColorTheorem.edge_time_iff, `FourColorTheorem.time_of_coloring]),
    ("Plane drawings", #[`FourColorTheorem.reduce_drawing]),
    ("Induction", #[`FourColorTheorem.finite_graph_of_checks, `FourColorTheorem.map_of_checks,
       `FourColorTheorem.compactness_of_drawings])]
  unless framework do
    for n in [5:12] do
      groups := groups.push (s!"Arity {n}", #[arityName n])
    for b in [0:64] do
      let mut names := #[]
      let lo := 10*b + 1
      let hi := min (10*b + 10) 633
      for i in [lo:hi+1] do
        names := names.push (caseName i)
      groups := groups.push (s!"Configurations {lo}..{hi}", names)
  kernelReplay env t groups

/-- A selected case range or arity is replayed together with every
declaration on which it relies. It does not assume a previously checked
environment, nor does it require the rest of the build to be complete. -/
unsafe def replayPart (modules roots : Array Name) : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules (modules.map fun m => {module := m}) {} fun env => do
    let source := env.toKernelEnv
    let t ← collect source roots
    for n in roots do requireTheorem t n
    checkAxioms t
    IO.println "Rechecking the selected proofs in an empty Lean kernel environment."
    (← IO.getStdout).flush
    let groups := roots.map fun n => (toString n, #[n])
    let checked ← kernelReplay source t groups
    for n in roots do
      let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"missing theorem {n}"
      IO.println s!"Kernel replay OK: {n}"
    IO.println "Selected proofs passed."

unsafe def replayCases (a b : String) : IO Unit := do
  let lo := a.toNat?.getD 0
  let hi := b.toNat?.getD 0
  unless 1 ≤ lo && lo ≤ hi && hi ≤ 633 do
    throw <| IO.userError "expected 1 ≤ FIRST ≤ LAST ≤ 633"
  let mut modules := #[]
  let mut roots := #[]
  for i in [lo:hi+1] do
    modules := modules.push (.str `FourColor.Reducibility s!"Cf{caseDigits i}")
    roots := roots.push (caseName i)
  replayPart modules roots

unsafe def replayArity (a : String) : IO Unit := do
  let n := a.toNat?.getD 0
  unless 5 ≤ n && n ≤ 11 do throw <| IO.userError "expected 5 ≤ K ≤ 11"
  replayPart #[.str (.str `FourColor.Present s!"P{n}") "Exclude"] #[arityName n]

unsafe def run (framework replay : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := if framework then `FourColorTheorem.Induction else `FourColorTheorem.Theorem
  let root := if framework then `FourColorTheorem.finite_graph_of_checks
              else `FourColorTheorem.four_color_theorem
  withImportModules #[{module := mod}] {} fun env => do
    let kernel := env.toKernelEnv
    let some (.thmInfo _) := kernel.find? root | throw <| IO.userError "root is not a theorem"
    IO.println s!"Inspecting {root}"
    let primary ← collect kernel #[root]
    verifyCore primary
    unless framework do verifyCases primary
    checkAxioms primary
    let extra := if framework then #[`FourColorTheorem.map_of_checks,
        `FourColorTheorem.compactness_of_drawings]
      else #[`FourColorTheorem.four_color_any, `FourColorTheorem.four_color_map,
        `FourColorTheorem.four_color_hypermap, `FourColorTheorem.positive_partition]
    let all ← collect kernel extra primary
    require all `FourColor.RealPlane.compactness_extension
    require all `FourColorTheorem.compactness_of_drawings
    checkAxioms all
    if replay then
      IO.println "Rechecking the dependency closure in an empty Lean kernel environment."
      (← IO.getStdout).flush
      let checked ← replayStages kernel all framework
      for n in extra.push root do
        let some (.thmInfo original) := kernel.find? n | throw <| IO.userError s!"no theorem {n}"
        let some (.thmInfo result) := checked.find? n | throw <| IO.userError s!"not replayed {n}"
        unless result.type == original.type do throw <| IO.userError s!"changed statement {n}"
        IO.println s!"Kernel replay OK: {n}"
    IO.println "Audit passed."

end ProofAudit

unsafe def main (args : List String) : IO Unit := do
  if let ["--cases", a, b] := args then return ← ProofAudit.replayCases a b
  if let ["--arity", n] := args then return ← ProofAudit.replayArity n
  for a in args do
    unless a == "--framework" || a == "--replay" do
      throw <| IO.userError "usage: lake env lean --run Verify.lean [--framework] [--replay] | --cases FIRST LAST | --arity K"
  ProofAudit.run ("--framework" ∈ args) ("--replay" ∈ args)
