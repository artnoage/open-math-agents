import OMAStatements.S_mo_220368



namespace Helper_mo_220368

open OMA.S_mo_220368


open MeasureTheory

theorem sonnet_result {Ω : Type*} {m : MeasurableSpace Ω} (f : MeasureTheory.Filtration ℕ m)
    (S : ℕ → Ω → WithTop ℕ) (T : Ω → WithTop ℕ)
    (hS : ∀ n, MeasureTheory.IsStoppingTime f (S n))
    (hT : MeasureTheory.IsStoppingTime f T)
    (hmono : ∀ ω, Monotone (fun n => S n ω))
    (hlim : ∀ ω, T ω = ⨆ n, S n ω) :
    (⨆ n, (hS n).measurableSpace) = hT.measurableSpace := by
  classical
  have hL : ∀ n k (B : Set Ω), MeasurableSet[f k] B →
      MeasurableSet[(hS n).measurableSpace] (B ∩ {ω | (k : WithTop ℕ) ≤ S n ω}) := by
    intro n k B hB
    refine ⟨?_, fun j => ?_⟩
    · exact le_iSup (fun t => f t) k _ (hB.inter ((hS n).measurableSet_ge k))
    · by_cases hkj : k ≤ j
      · have h1 : MeasurableSet[f j] B := f.mono hkj _ hB
        have h2 : MeasurableSet[f j] {ω | (k : WithTop ℕ) ≤ S n ω} :=
          f.mono hkj _ ((hS n).measurableSet_ge k)
        exact (h1.inter h2).inter ((hS n).measurableSet_le j)
      · have : (B ∩ {ω | (k : WithTop ℕ) ≤ S n ω}) ∩ {ω | S n ω ≤ j} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h1⟩, h2⟩
          have h3 := h1.trans h2
          exact hkj (by exact_mod_cast h3)
        have hm : MeasurableSet[f j] (∅ : Set Ω) := @MeasurableSet.empty _ (f j)
        rw [← this] at hm
        exact hm
  have hG : ∀ n s, MeasurableSet[(hS n).measurableSpace] s →
      MeasurableSet[⨆ n, (hS n).measurableSpace] s :=
    fun n s h => le_iSup (fun n => (hS n).measurableSpace) n s h
  have hge : ∀ (k : ℕ) ω, (k : WithTop ℕ) ≤ T ω ↔ ∃ n, (k : WithTop ℕ) ≤ S n ω := by
    intro k ω
    rw [hlim ω]
    constructor
    · intro h
      by_contra hne
      push Not at hne
      cases k with
      | zero => exact absurd (hne 0) (by simp)
      | succ k' =>
        have h1 : ∀ n, S n ω ≤ (k' : WithTop ℕ) := by
          intro n
          have := hne n
          rcases hx : S n ω with _ | x
          · rw [hx] at this
            exact absurd this (not_lt_of_ge le_top)
          · rw [hx] at this
            have h5 : x < k' + 1 := WithTop.coe_lt_coe.mp this
            exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp h5)
        have h2 : (⨆ n, S n ω) ≤ (k' : WithTop ℕ) := iSup_le h1
        have h3 : ((k' + 1 : ℕ) : WithTop ℕ) ≤ (k' : WithTop ℕ) := h.trans h2
        have h4 : k' + 1 ≤ k' := WithTop.coe_le_coe.mp h3
        omega
    · rintro ⟨n, hn⟩
      exact hn.trans (le_iSup (fun n => S n ω) n)
  have hk : ∀ (k : ℕ) (B : Set Ω), MeasurableSet[f k] B →
      MeasurableSet[⨆ n, (hS n).measurableSpace] (B ∩ {ω | (k : WithTop ℕ) ≤ T ω}) := by
    intro k B hB
    have : B ∩ {ω | (k : WithTop ℕ) ≤ T ω} = ⋃ n, B ∩ {ω | (k : WithTop ℕ) ≤ S n ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, hge k ω]
      constructor
      · rintro ⟨h1, n, h2⟩; exact ⟨n, h1, h2⟩
      · rintro ⟨n, h1, h2⟩; exact ⟨h1, n, h2⟩
    rw [this]
    exact MeasurableSet.iUnion fun n => hG n _ (hL n k B hB)
  have htop_iff : ∀ ω, T ω = ⊤ ↔ ∀ k : ℕ, (k : WithTop ℕ) ≤ T ω := by
    intro ω
    constructor
    · intro h k; rw [h]; exact le_top
    · intro h
      by_contra hne
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
      have h1 := h (x + 1)
      rw [← hx] at h1
      have h2 : x + 1 ≤ x := WithTop.coe_le_coe.mp h1
      omega
  have hTtop : MeasurableSet[⨆ n, (hS n).measurableSpace] {ω | T ω = ⊤} := by
    have : {ω | T ω = ⊤} = ⋂ k : ℕ, (Set.univ ∩ {ω | (k : WithTop ℕ) ≤ T ω}) := by
      ext ω
      simp [htop_iff ω]
    rw [this]
    exact MeasurableSet.iInter fun k => hk k Set.univ MeasurableSet.univ
  have hF : ∀ B : Set Ω, MeasurableSet[⨆ t, f t] B →
      MeasurableSet[⨆ n, (hS n).measurableSpace] (B ∩ {ω | T ω = ⊤}) := by
    intro B hB
    rw [← MeasurableSpace.generateFrom_iUnion_measurableSet] at hB
    refine MeasurableSpace.generateFrom_induction
      (⋃ t, {s | MeasurableSet[f t] s})
      (fun B _ => MeasurableSet[⨆ n, (hS n).measurableSpace] (B ∩ {ω | T ω = ⊤})) ?_ ?_ ?_ ?_ B hB
    · intro s hs _
      obtain ⟨k, hk'⟩ := Set.mem_iUnion.mp hs
      have : s ∩ {ω | T ω = ⊤} = (s ∩ {ω | (k : WithTop ℕ) ≤ T ω}) ∩ {ω | T ω = ⊤} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact le_top⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [this]
      exact (hk k s hk').inter hTtop
    · simp
    · intro s _ hs
      have : sᶜ ∩ {ω | T ω = ⊤} = {ω | T ω = ⊤} ∩ (s ∩ {ω | T ω = ⊤})ᶜ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq]
        tauto
      rw [this]
      exact hTtop.inter hs.compl
    · intro s _ hs
      rw [Set.iUnion_inter]
      exact MeasurableSet.iUnion hs
  apply le_antisymm
  · refine iSup_le fun n => ?_
    refine MeasureTheory.IsStoppingTime.measurableSpace_mono (hS n) hT (fun ω => ?_)
    rw [hlim ω]
    exact le_iSup (fun n => S n ω) n
  · intro A hA
    obtain ⟨hA1, hA2⟩ := hA
    have hdec : A = (⋃ k : ℕ, ((A ∩ {ω | T ω ≤ k}) ∩ {ω | (k : WithTop ℕ) ≤ T ω})) ∪
        (A ∩ {ω | T ω = ⊤}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion]
      constructor
      · intro h
        rcases hx : T ω with _ | x
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨x, ⟨h, le_rfl⟩, le_rfl⟩
      · rintro (⟨k, ⟨h, _⟩, _⟩ | ⟨h, _⟩) <;> exact h
    rw [hdec]
    refine (MeasurableSet.iUnion fun k => hk k _ (hA2 k)).union (hF A hA1)

end Helper_mo_220368

theorem OMA.solution : type_of% @OMA.S_mo_220368.main :=
  fun _ _ f S T hS hT hmono hlim => Helper_mo_220368.sonnet_result f S T hS hT hmono hlim
