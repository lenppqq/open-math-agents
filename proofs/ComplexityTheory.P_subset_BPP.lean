import FormalConjectures.Millennium.PvsNP

/-! Shorter proof of `ComplexityTheory.P_subset_BPP`: lift `M : FinTM2` to `Option M.K`
(using `none` as a single scratch stack and keeping `some M.k₀` with `M.inputAlphabet` as input),
parse the self-delimited first component, drain the random tape, restore the input, and run `M`. -/

open Turing Computability ComplexityTheory BitstringEncoding TM2 List
open Function (update update_idem iterate_add_apply Semiconj)
open Polynomial (X eval_add eval_X eval_ofNat)

namespace OMA.PBPP

def RIn {σ} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.tr {σ} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) :=
  let ⟨n₁, l₁, e₁⟩ := h₁; let ⟨n₂, l₂, e₂⟩ := h₂
  ⟨n₂ + n₁, by omega, by rw [iterate_add_apply, e₁, e₂]⟩

lemma ev_le (q : Polynomial ℕ) {a b} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add _ _ hp hq => simpa using add_le_add hp hq
  | monomial _ _ => simpa using Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma cfg_up (T : FinTM2) (l : Option T.Λ) (k₁ : T.K) (s : List (T.Γ k₁))
    (f : ∀ k, k = k₁ → List (T.Γ k)) (hf : f k₁ rfl = s) :
    (⟨l, T.initialState, fun k => @dite _ (k = k₁) (T.kDecidableEq k k₁) (f k) fun _ => []⟩ : T.Cfg) =
      ⟨l, T.initialState, update (fun _ => []) k₁ s⟩ := by
  congr 1; funext k; by_cases h : k = k₁
  · subst h; simp [update, hf]
  · simp [update, h]

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Option M.K → Type := fun k => Option.casesOn k (M.Γ M.k₀) M.Γ

def lS : Stmt M.Γ M.Λ M.σ → Stmt (G M) (M.Λ ⊕ Fin 3) (M.σ × Option (M.Γ M.k₀))
  | .push k f q => .push (some k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (some k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (some k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

def prg : M.Λ ⊕ Fin 3 → Stmt (G M) (M.Λ ⊕ Fin 3) (M.σ × Option (M.Γ M.k₀))
  | .inl l => lS M (M.m l)
  | .inr 0 =>
    .pop (some M.k₀) (fun v o => (v.1, o)) <| .branch (fun v => v.2.elim false e)
      (.pop (some M.k₀) (fun v o => (v.1, o)) <|
        .push none (fun v => v.2.getD (e.symm false)) <| .goto fun _ => .inr 0)
      (.goto fun _ => .inr 1)
  | .inr 1 =>
    .pop (some M.k₀) (fun v o => (v.1, o)) <|
      .branch (·.2.isSome) (.goto fun _ => .inr 1) (.goto fun _ => .inr 2)
  | .inr 2 =>
    .pop none (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.push (some M.k₀) (fun v => v.2.getD (e.symm false)) <| .goto fun _ => .inr 2)
      (.goto fun _ => .inl M.main)

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin; letI := M.Γk₀Fin
  { K := Option M.K, k₀ := some M.k₀, k₁ := some M.k₁, Γ := G M, Λ := M.Λ ⊕ Fin 3,
    main := .inr 0, σ := M.σ × Option (M.Γ M.k₀), initialState := (M.initialState, none),
    Γk₀Fin := M.Γk₀Fin, m := prg M e }

def mk (a : List (M.Γ M.k₀)) (S : ∀ k, List (M.Γ k)) : ∀ k : Option M.K, List (G M k)
  | none => a | some k => S k

variable {M e}

@[simp] lemma u0 (a a' : List (M.Γ M.k₀)) (S : ∀ k, List (M.Γ k)) :
    update (mk M a S) none a' = mk M a' S := by
  funext k; cases k <;> simp [update, mk]

@[simp] lemma us (a : List (M.Γ M.k₀)) (S : ∀ k, List (M.Γ k)) (k : M.K) (v : List (M.Γ k)) :
    update (mk M a S) (some k) v = mk M a (update S k v) := by
  funext k'; cases k' with
  | none => simp [update, mk]
  | some k' => by_cases h : k' = k <;> subst_vars <;> simp [update, mk, *]

lemma mk_up {d : DecidableEq (Option M.K)} (k : M.K) (v : List (M.Γ k)) :
    mk M [] (update (fun _ => []) k v) =
      @update _ (fun k' => List (G M k')) d (fun _ => []) (some k) v := by
  funext k'; cases k' with
  | none => simp [mk, update]
  | some k' =>
    by_cases h : k' = k
    · subst h; simp [mk, update]
    · simp [mk, update, h]

def lC (c : Cfg M.Γ M.Λ M.σ) : (N M e).Cfg := ⟨c.l.map .inl, (c.var, none), mk M [] c.stk⟩
def cf (l : Fin 3) (o : Option (M.Γ M.k₀)) (i a : List (M.Γ M.k₀)) : (N M e).Cfg :=
  ⟨some (.inr l), (M.initialState, o), mk M a (update (fun _ => []) M.k₀ i)⟩

lemma sA (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    stepAux (lS M q) (v, none) (mk M [] S) = lC (e := e) (stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | pop _ _ _ ih => simp only [lS, stepAux, us]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [lS, stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [lS, stepAux, ih₁, ih₂]; cases f v <;> rfl
  | goto | halt => rfl

lemma st1 (l : Fin 3) (o : Option (M.Γ M.k₀)) (i a : List (M.Γ M.k₀)) {d : (N M e).Cfg}
    (h : stepAux (prg M e (.inr l)) (M.initialState, o) (mk M a (update (fun _ => []) M.k₀ i)) = d) :
    RIn (N M e).step (cf l o i a) (some d) 1 := ⟨1, le_rfl, congrArg some h⟩

lemma p_run (s r : List Bool) (a : List (M.Γ M.k₀)) (o : Option (M.Γ M.k₀)) :
    RIn (N M e).step (cf 0 o ((delimit s ++ r).map e.symm) a)
      (some (cf 1 (some (e.symm false)) (r.map e.symm) ((s.map e.symm).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact st1 0 o _ a (by simp [delimit, prg, stepAux, mk, cf, update_idem]; rfl)
  | cons c s ih =>
    simpa [delimit, reverse_cons, append_assoc, Nat.add_comm] using
      (st1 0 o _ a (by simp [prg, stepAux, mk, cf, update_idem]; rfl)).tr
        (ih (e.symm c :: a) (some (e.symm c)))

lemma r_run (t a : List (M.Γ M.k₀)) (o : Option (M.Γ M.k₀)) :
    RIn (N M e).step (cf 1 o t a) (some (cf 2 none [] a)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact st1 1 o [] a (by simp [prg, stepAux, mk, cf]; rfl)
  | cons b t ih =>
    simpa [Nat.add_comm] using
      (st1 1 o (b :: t) a (by simp [prg, stepAux, mk, cf, update_idem]; rfl)).tr (ih (some b))

lemma m_run (a i : List (M.Γ M.k₀)) (o : Option (M.Γ M.k₀)) :
    RIn (N M e).step (cf 2 o i a) (some (lC (initList M (a.reverse ++ i)))) (a.length + 1) := by
  induction a generalizing i o with
  | nil =>
    have hi : initList M i = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ i⟩ :=
      cfg_up M _ M.k₀ i _ rfl
    simpa [hi, lC] using st1 2 o i [] (by simp [prg, stepAux, mk]; rfl)
  | cons c a ih =>
    simpa [reverse_cons, append_assoc, Nat.add_comm] using
      (st1 2 o i (c :: a) (by simp [prg, stepAux, mk, cf, update_idem]; rfl)).tr
        (ih (c :: i) (some c))

lemma hhl (s : List (M.Γ M.k₁)) : lC (e := e) (haltList M s) = haltList (N M e) s := by
  refine (congrArg lC (cfg_up M none M.k₁ s _ rfl)).trans
    (Eq.trans ?_ (cfg_up (N M e) none (N M e).k₁ s _ rfl).symm)
  dsimp [lC, N]; exact congrArg (Cfg.mk _ _) (mk_up M.k₁ s)

end OMA.PBPP

open OMA.PBPP in
theorem OMA.solution : type_of% @ComplexityTheory.P_subset_BPP := by
  intro L ⟨M⟩
  let e := M.inputAlphabet
  refine ⟨0, fun q => L q.1, ⟨{
    tm := N M.tm e, inputAlphabet := e, outputAlphabet := M.outputAlphabet,
    time := X + 2 + M.time, outputsFun := fun p => ?_ }⟩, by simp; norm_num⟩
  let s := bitEncode p.1; let t := bitEncode p.2
  have hinit : initList (N M.tm e) ((delimit s ++ t).map e.invFun) =
      cf 0 none ((delimit s ++ t).map e.symm) [] :=
    (cfg_up (N M.tm e) (some (N M.tm e).main) (N M.tm e).k₀ _ _ rfl).trans
      (by dsimp [cf, N]; exact congrArg (Cfg.mk _ _) (mk_up M.tm.k₀ _).symm)
  have h4 : RIn (N M.tm e).step (lC (initList M.tm (s.map e.symm)))
      (some (haltList (N M.tm e) ((bitEncode (L p.1)).map M.outputAlphabet.invFun)))
      (M.time.eval s.length) := by
    obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun p.1
    have hsc : Semiconj (Option.map (lC (M := M.tm) (e := e)))
        (flip bind M.tm.step) (flip bind (N M.tm e).step) := by
      rintro (_ | ⟨_ | l, v, S⟩) <;> [rfl; rfl; exact congrArg some (sA (M.tm.m l) v S).symm]
    exact ⟨k, hkl, ((hsc.iterate_right k (some _)).symm.trans
      (congrArg (Option.map lC) hk)).trans (congrArg some (hhl _))⟩
  have h1 := p_run (M := M.tm) (e := e) s t [] none
  have h2 := r_run (M := M.tm) (e := e) (t.map e.symm) (s.map e.symm).reverse (some (e.symm false))
  have h3 := m_run (M := M.tm) (e := e) (s.map e.symm).reverse [] none
  simp only [append_nil, reverse_reverse, length_reverse, length_map] at h1 h2 h3
  have hrun := hinit ▸ ((h1.tr h2).tr h3).tr h4
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (X + 2 + M.time).eval (delimit s ++ t).length := by
    simp only [length_append, length_delimit, eval_add, eval_X, eval_ofNat]
    have := ev_le M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega); omega
  exact Classical.choice (let ⟨n, hle, h⟩ := hrun; ⟨⟨⟨n, h⟩, hle.trans hb⟩⟩)
