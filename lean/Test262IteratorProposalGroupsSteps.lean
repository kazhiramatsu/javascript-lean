import Test262IteratorProposalGroupsRun

/-! Recover each successful assertion as a sequence of ordinary
reads, fresh array identities and a complete Array.from execution.
The comparison list does not drive generation or consumption. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalGroups
open Objects
open GeneratorMeta (key guarded)
open IteratorProposalSequence (Memory data Read value Collected collected home arrayCtor testFn)
open IteratorPlan (staticRead static_get)
open IteratorSurface (globalId)

def Dense (h : Memory) (id i : Nat) : List Nat → Prop
  | [] => True
  | n::ns => Read h id (Assign.indexKey i) (value n) ∧ Dense h id (i+1) ns

theorem contents {h id i ns} (ok : dense h id i ns = true) : Dense h id i ns := by
  induction ns generalizing i with
  | nil => exact True.intro
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨static_get (of_decide_eq_true head),ih tail⟩

def Element (h : Memory) (id i j : Nat) :=
  Read h id (Assign.indexKey i) (.object j) ∧ j ∈ (data h).arrays

theorem tagged {j : Nat} {ids : List Nat}
    (ok : ids.any (fun k => decide (j = k)) = true) : j ∈ ids := by
  induction ids with
  | nil => cases ok
  | cons i ids ih =>
    rw [List.any_cons,Bool.or_eq_true] at ok
    cases ok with
    | inl eq => rw [of_decide_eq_true eq]; exact .head _
    | inr tail => exact .tail _ (ih tail)

theorem found {h id i j} (ok : element h id i = some j) : Element h id i j := by
  unfold element at ok
  obtain ⟨v,read,ok⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object k =>
    obtain ⟨_,present,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨static_get read,tagged (guarded present)⟩
  | _ => cases ok

def Observed (h : Memory) (id : ObjectId) : Assertion → Prop
  | .length n => Read h id Assign.lengthKey (value n)
  | .array i =>
    Read h globalId (key "Array") (.object arrayCtor) ∧
    Read h arrayCtor (key "isArray") (.object testFn) ∧
    ∃ j, Element h id i j
  | .items i ns =>
    ∃ j, Element h id i j ∧ Read h j Assign.lengthKey (value ns.length) ∧ Dense h j 0 ns
  | .distinct i j => ∃ a b, Element h id i a ∧ Element h id j b ∧ a ≠ b

theorem observed {h id a} (ok : observe h id a = true) : Observed h id a := by
  cases a with
  | length n => exact static_get (of_decide_eq_true ok)
  | array i =>
    obtain ⟨names,existsId⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ctor,fn⟩ := Bool.and_eq_true_iff.mp names
    refine ⟨static_get (of_decide_eq_true ctor),static_get (of_decide_eq_true fn),?_⟩
    cases ev : element h id i with
    | none => rw [ev] at existsId; cases existsId
    | some j => exact ⟨j,found ev⟩
  | items i ns =>
    rw [observe] at ok
    cases ev : element h id i with
    | none => rw [ev] at ok; cases ok
    | some j =>
      rw [ev] at ok
      obtain ⟨len,elems⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨j,found ev,static_get (of_decide_eq_true len),contents elems⟩
  | distinct i j =>
    rw [observe] at ok
    cases first : element h id i with
    | none => rw [first] at ok; cases ok
    | some a =>
      rw [first] at ok
      cases second : element h id j with
      | none => rw [second] at ok; cases ok
      | some b =>
        rw [second] at ok
        exact ⟨a,b,found first,found second,of_decide_eq_true ok⟩

def Assertions (h : Memory) (id : ObjectId) : List Assertion → Prop
  | [] => True
  | a::as => Observed h id a ∧ Assertions h id as

theorem checked {h id as} (ok : List.all as (observe h id) = true) : Assertions h id as := by
  induction as with
  | nil => exact True.intro
  | cons a as ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨observed head,ih tail⟩

inductive Runs : Memory → Program → Memory → Prop where
  | nil : Runs h [] h
  | cons {q : Query} {id : ObjectId} (seq : values q.input = some ns)
      (got : Collected h ns q.method (value q.size) (.primitive q.option.value) id t)
      (assertions : Assertions t id q.assertions) (rest : Runs t qs u) : Runs h (q::qs) u

theorem executed {h p u} (ok : run h p = some u) : Runs h p u := by
  induction p generalizing h with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    unfold runOne at one
    obtain ⟨_,seq,one⟩ := Assign.bind_some_iff.mp one
    obtain ⟨⟨id,t⟩,got,one⟩ := Assign.bind_some_iff.mp one
    obtain ⟨_,obs,one⟩ := Assign.bind_some_iff.mp one
    cases one
    exact .cons seq (collected got) (checked (guarded obs)) (ih rest)

def Verified (p : Program) := ∃ t, Runs home p t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run home p with
  | none => rw [ran] at ok; cases ok
  | some h => exact ⟨_,executed ran⟩

end JsProof.Test262.IteratorProposalGroups
