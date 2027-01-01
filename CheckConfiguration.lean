import FourColorTheorem.FirstConfiguration
import Lean.Data.Json

/-! Export the diagram and the extension counts of the first configuration. -/
open FourColorTheorem.FirstConfiguration Lean

def main : IO Unit := do
  let points := List.finRange 10
  let cp := FourColor.cf001.cfprog
  let edges := points.flatMap fun i =>
    ((neighbors cp i.val).filter (fun j => i.val < j)).map (fun j => [i.val, j])
  let colors := fun {n : ℕ} (f : Fin n → Fin 4) => (List.finRange n).map (fun i => (f i).val)
  let l := distribution
  let result := Json.mkObj [
    ("drawing", Json.mkObj [
      ("positions", toJson (points.map fun i => [(positions i).1, (positions i).2])),
      ("edges", toJson edges)]),
    ("ring", toJson (FourColor.cprsize cp)),
    ("interior", toJson (FourColor.cpksize cp)),
    ("alternating", toJson (colors alternating)),
    ("changed", toJson (colors changed)),
    ("filled", toJson (colors filled)),
    ("counts", toJson [l.count 0, l.count 1, l.count 2]),
    ("totalBoundaries", toJson l.length),
    ("totalColorings", toJson l.sum),
    ("normalized", toJson (normalized.map colors))]
  IO.println result.compress
