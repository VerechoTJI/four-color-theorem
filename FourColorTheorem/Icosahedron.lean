import FourColorTheorem.Ring
import Mathlib.Data.Fin.VecNotation

namespace FourColorTheorem.Icosahedron

-- Poles 0 and 11, with the two pentagons 1–5 and 6–10 between them.
def table : Fin 12 → Fin 5 → Fin 12 :=
  ![![1, 2, 3, 4, 5],
    ![0, 2, 5, 6, 10],
    ![0, 1, 3, 6, 7],
    ![0, 2, 4, 7, 8],
    ![0, 3, 5, 8, 9],
    ![0, 1, 4, 9, 10],
    ![1, 2, 7, 10, 11],
    ![2, 3, 6, 8, 11],
    ![3, 4, 7, 9, 11],
    ![4, 5, 8, 10, 11],
    ![1, 5, 6, 9, 11],
    ![6, 7, 8, 9, 10]]
def coloring : Fin 12 → Fin 4 := ![0, 1, 2, 1, 2, 3, 3, 0, 3, 0, 2, 1]

def edge (x y : Fin 12) : Prop := ∃ i, table x i = y
instance (x y : Fin 12) : Decidable (edge x y) := by unfold edge; infer_instance

set_option maxHeartbeats 2000000

def graph : SimpleGraph (Fin 12) where
  Adj := edge
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem colored : graph.Colorable 4 := by
  have h : ∀ x y, edge x y → coloring x ≠ coloring y := by decide
  exact ⟨SimpleGraph.Coloring.mk coloring fun {x y} => h x y⟩

private theorem distinct : ∀ v i j, table v i = table v j → i = j := by decide

private theorem missed : ∀ v w : Fin 12, w ≠ v → ∃ i j, i ≠ j ∧
    ¬ edge w (table v i) ∧ ¬ edge w (table v j) := by decide

theorem uncovered (v : Fin 12) : ¬ Configuration graph {v}ᶜ v := by
  have hn (i) : neighbors graph {v}ᶜ v (table v i) := by
    have e : graph.Adj v (table v i) := ⟨i,rfl⟩
    exact ⟨e.ne.symm,e⟩
  rintro ((small | ⟨n,cover,_⟩) | ⟨n,ring,w,hw,k,sees⟩)
  · exact small ⟨fun i => table v (Fin.castSucc i),
      fun _ _ eq => Fin.castSucc_injective _ (distinct v _ _ eq), fun _ => hn _⟩
  · choose f hf using fun i => cover _ (hn i)
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    exact ne (distinct v i j ((hf i).symm.trans ((congrArg n eq).trans (hf j))))
  · obtain ⟨i,j,ne,hi,hj⟩ := missed v w hw
    have only (a) (miss : ¬ edge w (table v a)) : table v a = n k := by
      obtain ⟨b, hb⟩ := ring.cover _ (hn a)
      have bk : b = k := by
        by_contra h
        exact miss (hb ▸ sees b h : graph.Adj w (table v a))
      exact hb.symm.trans (congrArg n bk)
    exact ne (distinct v i j ((only i hi).trans (only j hj).symm))

end FourColorTheorem.Icosahedron
