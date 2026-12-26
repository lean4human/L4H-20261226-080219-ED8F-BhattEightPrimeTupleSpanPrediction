import Target
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

private def ed8fTuple : List ℕ :=
  [0, 8, 12, 20, 26, 32, 36, 42, 50, 56, 60, 68, 72, 78, 86, 92,
   98, 102, 110, 116, 120, 126, 132, 140, 146, 152, 158, 162, 170, 176, 182, 188]

private lemma ed8fTuple_admissible (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ ∀ x ∈ ed8fTuple, x % p ≠ r := by
  by_cases hle : p ≤ 32
  · have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exact ⟨4, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exact ⟨3, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exact ⟨7, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exact ⟨5, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exact ⟨11, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exact ⟨9, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exact ⟨7, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exfalso; norm_num at hp
    · exact ⟨6, by omega, by decide⟩
    · exfalso; norm_num at hp
    · exact ⟨4, by omega, by decide⟩
    · exfalso; norm_num at hp
  · push Not at hle
    let S : Finset ℕ := (ed8fTuple.map (fun x => x % p)).toFinset
    have hcard : S.card < (Finset.range p).card := by
      rw [Finset.card_range]
      calc S.card ≤ (ed8fTuple.map (fun x => x % p)).length := List.toFinset_card_le _
        _ = ed8fTuple.length := List.length_map _
        _ = 32 := rfl
        _ < p := hle
    obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
    intro x hx hmod
    apply hr_not
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨x, hx, hmod⟩

private def ed8fGapOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y ∧ y ≤ x + 8) && ed8fGapOk (y :: rest)

private lemma ed8f_chain_step :
    ∀ (l : List ℕ) (a b m : ℕ),
      ed8fGapOk l = true →
      l.head? = some a → l.getLast? = some b →
      a ≤ m → m < b →
      ∃ x ∈ l, m < x ∧ x ≤ m + 8
  | [], _, _, _, _, hhead, _, _, _ => by simp at hhead
  | [x], a, b, m, _, hhead, hlast, h1, h2 => by
      simp at hhead hlast
      omega
  | x :: y :: rest, a, b, m, hch, hhead, hlast, h1, h2 => by
      simp at hhead
      subst hhead
      simp only [ed8fGapOk, Bool.and_eq_true, decide_eq_true_eq] at hch
      by_cases hmy : m < y
      · exact ⟨y, by simp, hmy, by omega⟩
      · have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
        obtain ⟨z, hz_mem, hz1, hz2⟩ := ed8f_chain_step (y :: rest) y b m hch.2 rfl hlast' (by omega) h2
        exact ⟨z, List.mem_cons_of_mem x hz_mem, hz1, hz2⟩

private lemma ed8fTuple_chain : ed8fGapOk ed8fTuple = true := rfl

private lemma ed8fTuple_step (m : ℕ) (hm : m < 188) :
    ∃ x ∈ ed8fTuple, m < x ∧ x ≤ m + 8 :=
  ed8f_chain_step ed8fTuple 0 188 m ed8fTuple_chain rfl rfl (Nat.zero_le m) hm

private lemma ed8f_prime_strictMono : StrictMono bhattPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma ed8f_prime_isPrime (k : ℕ) : (bhattPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma ed8f_exists_index {q : ℕ} (hq : q.Prime) : ∃ k : ℕ, bhattPrime k = q :=
  ⟨Nat.count Nat.Prime q, Nat.nth_count hq⟩

private lemma ed8f_prime_zero : bhattPrime 0 = 2 := by
  have hge : 2 ≤ bhattPrime 0 := (ed8f_prime_isPrime 0).two_le
  obtain ⟨k, hk⟩ := ed8f_exists_index Nat.prime_two
  have hle : bhattPrime 0 ≤ bhattPrime k := ed8f_prime_strictMono.monotone (Nat.zero_le k)
  omega

private lemma ed8f_not_prime_114_122 : ∀ m : ℕ, 114 ≤ m → m ≤ 122 → ¬ m.Prime := by
  intro m h1 h2
  interval_cases m <;> norm_num

private lemma ed8f_composite_block (N : ℕ) (hN : 10 ≤ N) :
    ∀ k : ℕ, 2 ≤ k → k ≤ 10 → ¬ (N.factorial + k).Prime := by
  intro k hk2 hk10 hp
  have hdvd1 : k ∣ N.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hdvd : k ∣ N.factorial + k := dvd_add hdvd1 (dvd_refl k)
  have hlt : k < N.factorial + k := by
    have : 0 < N.factorial := Nat.factorial_pos N
    omega
  rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | h2 <;> omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro hTuples
  obtain ⟨t, ht123, htPrime⟩ := hTuples ed8fTuple ed8fTuple_admissible 123
  have ht0 : t.Prime := by
    have := htPrime 0 (by decide)
    simpa using this
  have ht188 : (t + 188).Prime := htPrime 188 (by decide)
  obtain ⟨k0, hk0⟩ := ed8f_exists_index ht0
  obtain ⟨k1, hk1⟩ := ed8f_exists_index ht188
  have hk01 : k0 < k1 := by
    by_contra h
    push Not at h
    have := ed8f_prime_strictMono.monotone h
    omega
  have hmid : ∀ j : ℕ, k0 ≤ j → j < k1 → bhattPrime (j + 1) ≤ bhattPrime j + 8 := by
    intro j hj0 hj1
    have hlow : t ≤ bhattPrime j := by
      rw [← hk0]
      exact ed8f_prime_strictMono.monotone hj0
    have hhigh : bhattPrime j < t + 188 := by
      rw [← hk1]
      exact ed8f_prime_strictMono hj1
    obtain ⟨x, hx_mem, hx_gt, hx_le⟩ := ed8fTuple_step (bhattPrime j - t) (by omega)
    obtain ⟨m, hm_eq⟩ := ed8f_exists_index (htPrime x hx_mem)
    have hjm : j < m := by
      by_contra h
      push Not at h
      have := ed8f_prime_strictMono.monotone h
      omega
    have hle : bhattPrime (j + 1) ≤ bhattPrime m := ed8f_prime_strictMono.monotone hjm
    omega
  have hex_ge114 : ∃ m : ℕ, 114 ≤ bhattPrime m := ⟨k0, by omega⟩
  let m1 : ℕ := Nat.find hex_ge114
  have hm1_ge : 114 ≤ bhattPrime m1 := Nat.find_spec hex_ge114
  have hm1_pos : 0 < m1 := by
    by_contra h
    have hm0 : m1 = 0 := by omega
    rw [hm0, ed8f_prime_zero] at hm1_ge
    omega
  have hm1_le : m1 ≤ k0 := Nat.find_min' hex_ge114 (by omega)
  have hm1_prev : bhattPrime (m1 - 1) < 114 := by
    have := Nat.find_min hex_ge114 (show m1 - 1 < m1 by omega)
    omega
  have hm1_ge123 : 123 ≤ bhattPrime m1 := by
    by_contra h
    push Not at h
    exact ed8f_not_prime_114_122 (bhattPrime m1) hm1_ge (by omega) (ed8f_prime_isPrime m1)
  have hm1_gap : bhattPrime (m1 - 1) + 8 < bhattPrime m1 := by omega
  let Sleft : Finset ℕ := (Finset.range (k0 + 1)).filter
    (fun m => 0 < m ∧ bhattPrime (m - 1) + 8 < bhattPrime m)
  have hSleft_ne : Sleft.Nonempty := by
    refine ⟨m1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm1_pos, hm1_gap⟩⟩
  let i : ℕ := Sleft.max' hSleft_ne
  have hi_mem : i ∈ Sleft := Finset.max'_mem Sleft hSleft_ne
  have hi_le : i ≤ k0 := by
    have := (Finset.mem_filter.mp hi_mem).1
    rw [Finset.mem_range] at this
    omega
  have hi_pos : 0 < i := (Finset.mem_filter.mp hi_mem).2.1
  have hi_gap : bhattPrime (i - 1) + 8 < bhattPrime i := (Finset.mem_filter.mp hi_mem).2.2
  have hleft_step : ∀ j : ℕ, i ≤ j → j < k0 → bhattPrime (j + 1) ≤ bhattPrime j + 8 := by
    intro j hj1 hj2
    by_contra h
    push Not at h
    have hmem : j + 1 ∈ Sleft := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      simpa using h
    have hle := Finset.le_max' Sleft (j + 1) hmem
    omega
  let N : ℕ := bhattPrime k1 + 10
  have hN10 : 10 ≤ N := by omega
  have hlt_fac : bhattPrime k1 < N.factorial + 2 := by
    have hle : N ≤ N.factorial := Nat.self_le_factorial N
    omega
  obtain ⟨q_big, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N.factorial + 11)
  obtain ⟨r_big, hr_big⟩ := ed8f_exists_index hq_prime
  have hex_fac : ∃ r : ℕ, N.factorial + 2 ≤ bhattPrime r := ⟨r_big, by omega⟩
  let r1 : ℕ := Nat.find hex_fac
  have hr1_ge : N.factorial + 2 ≤ bhattPrime r1 := Nat.find_spec hex_fac
  have hr1_gt : k1 < r1 := by
    by_contra h
    push Not at h
    have := ed8f_prime_strictMono.monotone h
    omega
  have hr1_prev : bhattPrime (r1 - 1) < N.factorial + 2 := by
    have := Nat.find_min hex_fac (show r1 - 1 < r1 by omega)
    omega
  have hr1_ge11 : N.factorial + 11 ≤ bhattPrime r1 := by
    by_contra h
    push Not at h
    have hk2 : 2 ≤ bhattPrime r1 - N.factorial := by omega
    have hk10 : bhattPrime r1 - N.factorial ≤ 10 := by omega
    have heq : N.factorial + (bhattPrime r1 - N.factorial) = bhattPrime r1 := by omega
    have hnp := ed8f_composite_block N hN10 (bhattPrime r1 - N.factorial) hk2 hk10
    rw [heq] at hnp
    exact hnp (ed8f_prime_isPrime r1)
  have hex_right : ∃ e : ℕ, k1 ≤ e ∧ bhattPrime e + 8 < bhattPrime (e + 1) := by
    refine ⟨r1 - 1, by omega, ?_⟩
    have : r1 - 1 + 1 = r1 := by omega
    rw [this]
    omega
  let e : ℕ := Nat.find hex_right
  have he_ge : k1 ≤ e := (Nat.find_spec hex_right).1
  have he_gap : bhattPrime e + 8 < bhattPrime (e + 1) := (Nat.find_spec hex_right).2
  have hright_step : ∀ j : ℕ, k1 ≤ j → j < e → bhattPrime (j + 1) ≤ bhattPrime j + 8 := by
    intro j hj1 hj2
    by_contra h
    push Not at h
    exact Nat.find_min hex_right hj2 ⟨hj1, h⟩
  refine ⟨i, e - i + 1, hi_pos, ?_, ?_⟩
  · refine ⟨by omega, Or.inr hi_gap, ?_, ?_⟩
    · intro j hj
      have hij : i + j < e := by omega
      by_cases h1 : i + j < k0
      · exact hleft_step (i + j) (by omega) h1
      · by_cases h2 : i + j < k1
        · exact hmid (i + j) (by omega) h2
        · exact hright_step (i + j) (by omega) hij
    · have h1 : i + (e - i + 1) - 1 = e := by omega
      have h2 : i + (e - i + 1) = e + 1 := by omega
      rw [h1, h2]
      exact he_gap
  · unfold bhattSpan
    have h1 : i + (e - i + 1) - 1 = e := by omega
    rw [h1]
    have hle_i : bhattPrime i ≤ bhattPrime k0 := ed8f_prime_strictMono.monotone hi_le
    have hle_e : bhattPrime k1 ≤ bhattPrime e := ed8f_prime_strictMono.monotone he_ge
    omega
