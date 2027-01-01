import FourColorTheorem.BoundaryCounts
import FourColorTheorem.Clique
import FourColorTheorem.StraightLine
import FourColorTheorem.ArithmeticWidth
import FourColor.Configurations

/-!
# Reading the first configuration

The ring goes first, in cpring order, followed by the four interior faces.
On the graph with one vertex per face we count direct extensions. A
C-reducibility proof has a different task. It also takes account of
recolorings compatible with the exterior. See FourColor.cf001_reducible.
-/

namespace FourColorTheorem.FirstConfiguration
open FourColor FourColorStudy Grid BoundaryCounts Separation
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

theorem program : configProg cf001.cfprog ∧ cprsize cf001.cfprog = 6 ∧
    cpksize cf001.cfprog = 4 := by decide +kernel

def neighbors (cp : Cprog) (i : ℕ) : List ℕ :=
  let s := (List.range (cprsize cp + cpksize cp)).map (· == i)
  let mask := cpadj ⟨s.take (cprsize cp), s.drop (cprsize cp)⟩ cp
  (mask.mr ++ mask.mk).zipIdx.filterMap (fun p => if p.1 then some p.2 else none)

def table : Fin 10 → List ℕ :=
  ![[1,5,6,8], [0,2,6], [1,3,6,9], [2,4,7,9], [3,5,7], [0,4,7,8],
    [0,1,2,8,9], [3,4,5,8,9], [0,5,6,7,9], [2,3,6,7,8]]

theorem from_program : ∀ i : Fin 10, neighbors cf001.cfprog i = table i := by
  decide +kernel

def graph : SimpleGraph (Fin 10) where
  Adj i j := j.val ∈ table i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance (x y : Fin 10) : Decidable (graph.Adj x y) :=
  inferInstanceAs (Decidable (y.val ∈ table x))

theorem adj_iff (i j : Fin 10) : graph.Adj i j ↔ j.val ∈ neighbors cf001.cfprog i := by
  rw [from_program]; rfl

def positions : Fin 10 → Point :=
  ![(9,29), (41,8), (70,29), (69,78), (41,100), (9,78),
    (40,34), (40,72), (27,55), (52,54)]

set_option maxHeartbeats 4000000 in
theorem planar : IsPlaneEmbeddable graph := by
  have h : ∀ x y, positions x = positions y → x = y := by decide +kernel
  exact drawable (p := positions) ⟨fun {_ _} => h _ _, by decide +kernel, by decide +kernel⟩

def rim (i : Fin 6) : Fin 10 := i.castLE (by decide)

theorem rim_cycle : ∀ i j, graph.Adj (rim i) (rim j) ↔ i+1 = j ∨ j+1 = i := by
  decide +kernel

def alternating : Fin 6 → Fin 4 := ![0,1,0,1,0,1]
def changed : Fin 6 → Fin 4 := ![0,1,0,1,0,2]
def filled : Fin 10 → Fin 4 := ![0,1,0,1,0,2,3,3,1,2]

theorem valid : (∀ x y, graph.Adj x y → filled x ≠ filled y) ∧
    (∀ i, filled (rim i) = changed i) := by decide +kernel

def vertices := (List.finRange 10).reverse
def boundaryVertices := (List.finRange 6).reverse

theorem computed (b : Fin 6 → Fin 4) : completions graph rim 0 vertices b = ways graph rim b :=
  completions_eq graph rim 0 vertices (List.nodup_reverse.mpr (List.nodup_finRange 10))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x)) b

theorem stuck : HasCount graph rim 4 0 alternating := by
  unfold HasCount
  rw [← computed]
  decide +kernel

theorem unique : HasCount graph rim 4 1 changed := by
  unfold HasCount
  rw [← computed]
  decide +kernel

def distribution := sizes graph rim (0 : Fin 4) vertices boundaryVertices

theorem distribution_eq (k : ℕ) :
    distribution.count k = multiplicity graph rim 4 k :=
  count_sizes graph rim 0 vertices boundaryVertices
    (List.nodup_reverse.mpr (List.nodup_finRange 10))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x))
    (List.nodup_reverse.mpr (List.nodup_finRange 6))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x)) k

def edgePair : Fin 2 → Fin 6 := ![0,1]

theorem linked : ∀ i j, i ≠ j → graph.Adj (rim (edgePair i)) (rim (edgePair j)) :=
  by decide +kernel

def fixed : Fin 2 ↪ Fin 4 := Fin.castSuccEmb.trans Fin.castSuccEmb

def representatives := fixedSizes graph rim edgePair (0 : Fin 4) vertices boundaryVertices fixed

theorem scaled (k : ℕ) : multiplicity graph rim 4 k = 12 * representatives.count k :=
  fixed_counts graph rim edgePair linked 0 vertices boundaryVertices fixed
    (List.nodup_reverse.mpr (List.nodup_finRange 10))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x))
    (List.nodup_reverse.mpr (List.nodup_finRange 6))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x)) k

set_option maxHeartbeats 8000000 in
theorem frequencies : representatives.length = 61 ∧ representatives.count 0 = 29 ∧
    representatives.count 1 = 16 ∧ representatives.count 2 = 16 ∧
    (∀ x ∈ representatives, x ≤ 2) := by decide +kernel

theorem ring_count : graphPartition (graph.comap rim) 4 = 732 := by
  have h := Clique.compute (graph.comap rim) edgePair linked fixed 0
    (List.nodup_reverse.mpr (List.nodup_finRange 6))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x))
  rw [h]
  have size := frequencies.1
  rw [representatives, fixedSizes, List.length_map, boundaryVertices] at size
  rw [size]
  rfl

theorem boundary_counts :
    multiplicity graph rim 4 0 = 348 ∧ multiplicity graph rim 4 1 = 192 ∧
    multiplicity graph rim 4 2 = 192 ∧ ∀ k, 2 < k → multiplicity graph rim 4 k = 0 := by
  obtain ⟨_,a,b,c,d⟩ := frequencies
  rw [scaled, scaled, scaled, a,b,c]
  refine ⟨rfl,rfl,rfl,fun k h => ?_⟩
  have hv : k ∉ representatives := fun mem => h.not_ge (d k mem)
  rw [scaled, List.count_eq_zero_of_not_mem hv, Nat.mul_zero]

def triangle : Fin 3 → Fin 10 := ![0,1,6]

theorem is_triangle : ∀ i j, i ≠ j → graph.Adj (triangle i) (triangle j) :=
  by decide +kernel

def normalized := Enumeration.search graph (Clique.pins triangle Fin.castSuccEmb) 0 vertices

set_option maxHeartbeats 4000000 in
theorem normalized_count : normalized.length = 24 := by decide +kernel

/-- This is an independent count, with one triangle's colors fixed. -/
theorem count : graphPartition graph 4 = 576 := by
  have h := Clique.compute graph triangle is_triangle (Fin.castSuccEmb (n := 3)) 0
    (List.nodup_reverse.mpr (List.nodup_finRange 10))
    (fun x => List.mem_reverse.mpr (List.mem_finRange x))
  change graphPartition graph 4 = 24 * normalized.length at h
  rw [h, normalized_count]

open scoped Classical in
theorem piece_width {V I : Type} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (u : I → V) (n : ℕ) (F : Level) :
    sacWidth (piece F G u n) = (graphPartition G n : ℝ) := by
  rw [piece, TimeBands.width_encode F sacWidth sacWidth_cell, sum_ways (G := G) u n,
    Nat.cast_sum]

theorem width (F : Level) : sacWidth (piece F graph rim 4) = 576 := by
  rw [piece_width, count]
  norm_num

end FourColorTheorem.FirstConfiguration
