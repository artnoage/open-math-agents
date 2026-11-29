import OMAStatements.S_mo_129414
import Mathlib

/-!
# Proof of `mo-129414`

We exhibit `E = Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)` and `G = Multiplicative (ZMod 2)`
with `p` projecting onto the first factor modulo `2`.
-/

namespace Gemini1Mo129414

open OMA.S_mo_129414

abbrev C4 := Multiplicative (ZMod 4)
abbrev C2 := Multiplicative (ZMod 2)
abbrev S3 := Equiv.Perm (Fin 3)
abbrev E := C4 × S3

def mod2Hom : C4 →* C2 :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

def projHom : E →* C2 :=
  mod2Hom.comp (MonoidHom.fst C4 S3)

lemma projHom_surjective : Function.Surjective projHom := by
  intro g
  refine ⟨(Multiplicative.ofAdd (Multiplicative.toAdd g).val, 1), ?_⟩
  revert g
  decide

lemma projHom_outer : TrivialOuterAction projHom := by
  rintro ⟨a, σ⟩
  refine ⟨(1, σ), ?_, ?_⟩
  · simp [MonoidHom.mem_ker, projHom]
  · rintro ⟨b, τ⟩ _
    exact Prod.ext (by simp [mul_inv_cancel_comm]) rfl

lemma projHom_not_central : ¬ CentralKernel projHom := by
  intro hc
  let n : E := (1, Equiv.swap 0 1)
  let e : E := (1, Equiv.swap 1 2)
  have hn : n ∈ projHom.ker := by simp [n, MonoidHom.mem_ker, projHom]
  have hcomm : (Equiv.swap 0 1 : S3) * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 :=
    congr_arg Prod.snd (hc n hn e)
  revert hcomm
  decide

lemma c4_sq_eq_one_imp_mod2_one (x : C4) (hx : x * x = 1) : mod2Hom x = 1 := by
  revert x hx
  decide

lemma projHom_not_splits : ¬ Splits projHom := by
  rintro ⟨s, hs⟩
  let g : C2 := Multiplicative.ofAdd 1
  have hg2 : g * g = 1 := by decide
  have hs2 : (s g).1 * (s g).1 = 1 := by
    have h1 : s g * s g = 1 := by rw [← map_mul, hg2, map_one]
    exact congr_arg Prod.fst h1
  have hmod1 : mod2Hom (s g).1 = 1 := c4_sq_eq_one_imp_mod2_one (s g).1 hs2
  have hmodg : mod2Hom (s g).1 = g := hs g
  have hge1 : g = 1 := hmodg.symm.trans hmod1
  revert hge1
  decide

theorem main_thm : ∃ (E₀ G₀ : Type) (eGroup : Group E₀) (gGroup : Group G₀),
    @HasExample E₀ G₀ eGroup gGroup :=
  ⟨E, C2, inferInstance, inferInstance, projHom, projHom_surjective,
    projHom_outer, projHom_not_central, projHom_not_splits⟩

end Gemini1Mo129414

theorem OMA.solution : type_of% @OMA.S_mo_129414.main :=
  Gemini1Mo129414.main_thm
