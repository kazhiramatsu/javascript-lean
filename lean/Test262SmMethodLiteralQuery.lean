import Test262SmMethodLiteralObject

/-!
All successful observations entail actual Get, Invoke or Call steps with their receivers and post-call heaps. The argument projection uses the returned object. An absent read is required before the inequality with a numeric literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

inductive Site where
  | here
  | other
  | target (k : Key)
  deriving Lean.ToExpr

def site (s : State) : Site → Option Nat
  | .here => some home
  | .other => s.other
  | .target k => do
    let .object i ← Indexed.read s.heap home k | none
    pure i

inductive Query where
  | read
  | different (n : Nat)
  | invoke (args : List V) (project : Option Key := none)
  | via
  | own
  deriving Lean.ToExpr

def inspect (s : State) (i : Nat) (k : Key) : Query → Option (Outcome Unit V)
  | .read => Objects.get (hooks s) s.heap i k (.object i) 4
  | .different n => do
    let (.normal .undef,t) ← Objects.get (hooks s) s.heap i k (.object i) 4 | none
    pure (.normal (flag (!HarnessSelf.equal .undef (num n))),t)
  | .invoke xs none => Invocation.invoke (ops s) s.heap (.object i) k xs
  | .invoke xs (some j) => do
    let (.normal (.object r),t) ← Invocation.invoke (ops s) s.heap (.object i) k xs | none
    Objects.get deny t r j (.object r) 3
  | .via => do
    let () ← verify s.heap i "call" (.object 5)
    Invocation.apply (ops s) s.heap .undef [] (.object i)
  | .own => do
    let () ← verify s.heap i "hasOwnProperty" (.object 4)
    let o ← s.heap.node i
    pure (.normal (flag (o.own k).isSome),s.heap)

def Inspected (s : State) (i : Nat) (k : Key) (v : V) (h : Store) : Query → Prop
  | .read => Get (hooks s) s.heap i k (.object i) 4 (.normal v,h)
  | .different n => ∃ t, Get (hooks s) s.heap i k (.object i) 4 (.normal .undef,t) ∧
      Value.undef ≠ num n ∧ v = flag true ∧ h = t
  | .invoke xs none => Invocation.Invoked (ops s) s.heap (.object i) k xs (.normal v,h)
  | .invoke xs (some j) => ∃ r t, Invocation.Invoked (ops s) s.heap (.object i) k xs
      (.normal (.object r),t) ∧ Get deny t r j (.object r) 3 (.normal v,h)
  | .via => Indexed.read s.heap i (key "call") = some (.object 5) ∧
      Invocation.Applied (ops s) s.heap .undef [] (.object i) (.normal v,h)
  | .own => Indexed.read s.heap i (key "hasOwnProperty") = some (.object 4) ∧
      ∃ o, s.heap.node i = some o ∧ v = flag (o.own k).isSome ∧ h = s.heap

theorem inspect_iff {s i k v h q} :
    inspect s i k q = some (.normal v,h) ↔ Inspected s i k v h q := by
  cases q with
  | read => exact get_iff.symm
  | different n =>
    constructor
    · intro ok
      obtain ⟨⟨out,t⟩,seen,done⟩ := unpack ok
      split at done <;> try contradiction
      rename_i eq
      cases eq
      cases done
      exact ⟨_,get_iff.mpr seen,⟨(by intro e;cases e),rfl,rfl⟩⟩
    · rintro ⟨_,found,_,rfl,rfl⟩
      exact repack (get_iff.mp found) rfl
  | invoke xs projection =>
    cases projection with
    | none => exact Invocation.invoke_iff
    | some j =>
      constructor
      · intro ok
        obtain ⟨⟨out,t⟩,called,more⟩ := unpack ok
        split at more <;> try contradiction
        rename_i eq
        cases eq
        exact ⟨_,_,Invocation.invoke_iff.mp called,get_iff.mpr more⟩
      · rintro ⟨_,_,called,found⟩
        exact repack (Invocation.invoke_iff.mpr called) (get_iff.mp found)
  | via =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,read,called⟩ := unpack ok
      exact ⟨verify_iff.mp read,Invocation.apply_iff.mp called⟩
    · rintro ⟨read,called⟩
      exact repack (verify_iff.mpr read) (Invocation.apply_iff.mpr called)
  | own =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,read,more⟩ := unpack ok
      obtain ⟨_,node,done⟩ := unpack more
      cases done
      exact ⟨verify_iff.mp read,_,node,rfl,rfl⟩
    · rintro ⟨read,_,node,rfl,rfl⟩
      exact repack (verify_iff.mpr read) (repack node rfl)

def check (s : State) (owner : Site) (k : Key) (q : Query) (expected : V) : Option State := do
  let i ← site s owner
  let (.normal v,t) ← inspect s i k q | none
  guard (HarnessSelf.equal v expected)
  pure {s with heap:=t}

def Inspects (s : State) (owner : Site) (k : Key) (q : Query) (expected : V) (u : State) :=
  ∃ i h, site s owner = some i ∧ Inspected s i k expected h q ∧ u = {s with heap:=h}

theorem check_iff {s owner k q expected u} :
    check s owner k q expected = some u ↔ Inspects s owner k q expected u := by
  constructor
  · intro ok
    obtain ⟨i,atSite,more⟩ := unpack ok
    obtain ⟨⟨out,t⟩,seen,eq⟩ := unpack more
    cases out with
    | normal v =>
      obtain ⟨_,cmp,done⟩ := unpack eq
      have same := (HarnessSelf.same_iff _ _).mp (guarded cmp)
      cases same
      cases done
      exact ⟨_,_,atSite,inspect_iff.mp seen,rfl⟩
    | _ => cases eq
  · rintro ⟨_,_,atSite,seen,rfl⟩
    exact repack atSite (repack (inspect_iff.mpr seen)
      (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) rfl))

end JsProof.Test262.SmMethodLiteral
