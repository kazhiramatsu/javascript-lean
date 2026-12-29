import Test262UriLiteralCall

/-!
Tests use one call per observation. A normal equality skips a potential second comparison. A catch uses OrdinaryHasInstance. The harness callback compares an inherited constructor by identity. Fresh errors are threaded through the same heap across checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriLiteral
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open UriReject (Ready native)
open ErrorFamily (World Message)

inductive Alternate where
  | literal (input text : Text)
  | lowerTail (input front rest : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expect where
  | equal (text : Text) (otherwise : Option Alternate)
  | catchInstance
  | assertConstructor
  deriving Repr, DecidableEq, Lean.ToExpr

structure Row where
  kind : Native
  arg : Text
  expected : Expect
  deriving Repr, DecidableEq, Lean.ToExpr

def Expect.result : Expect → UriCodec.Result
  | .equal s _ => .normal s
  | .catchInstance | .assertConstructor => .uriError

def Expect.allocations : Expect → Nat
  | .equal .. => 0
  | .catchInstance | .assertConstructor => 1

abbrev Program := List Row

def valid (row : Row) := checked row.kind row.arg row.expected.result

def count : Program → Nat
  | [] => 0
  | x::xs => x.expected.allocations + count xs

/-- This certificate supports the short-circuit case only. Even if a
fallback would have succeeded, a mismatched first result is rejected. -/
inductive Observed (h : World) : Expect → World → Prop where
  | normal : Observed h (.equal s fallback) h
  | caught (alloc : h.build native.proto msg = (.object i,t))
    (fresh : h.heap.node i = none)
    (instanceTest : UriReject.instanceOf t (.object i)) : Observed h .catchInstance t
  | asserted (alloc : h.build native.proto msg = (.object i,t))
    (fresh : h.heap.node i = none)
    (ownRealm : ∀ call, Get call t.heap i (GeneratorMeta.key "constructor") (.object i) 12
        (.normal (.object native.ctor),t.heap)) : Observed h .assertConstructor t

theorem observe (ready : Ready h) (e : Expect) (msg : Message) :
    ∃ t, Ready t ∧ Observed h e t := by
  obtain ⟨id,eq,fresh,node,_⟩ := ErrorFamily.built h native.proto msg
  have next := ready.build msg
  cases e
  · exact ⟨_,ready,.normal⟩
  · exact ⟨_,next,.caught (Prod.ext eq rfl) fresh (UriReject.caught next node)⟩
  · exact ⟨_,next,.asserted (Prod.ext eq rfl) fresh (constructor_read next node)⟩

theorem Observed.allocations (ok : Observed h e t) :
    t.heap.nodes.length = h.heap.nodes.length + e.allocations := by
  cases ok with
  | normal => rfl
  | caught alloc _ _ | asserted alloc _ _ =>
    cases alloc
    change (h.heap.nodes ++ [_]).length = _ + 1
    rw [List.length_append]
    rfl

inductive Runs : World → Program → World → Prop where
  | done : Runs h [] h
  | next (call : Call x.kind x.arg x.expected.result)
    (seen : Observed h x.expected t) (more : Runs t xs u) : Runs h (x::xs) u

theorem Runs.size (ok : Runs h xs t) :
    t.heap.nodes.length = h.heap.nodes.length + count xs := by
  induction ok with
  | done => rfl
  | next _ obs _ ih => rw [ih,obs.allocations,count,Nat.add_assoc]

theorem Runs.checks (ok : Runs h xs t) : xs.all valid = true := by
  induction ok with
  | done => rfl
  | next checkedCall _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨checked_iff.mpr checkedCall,ih⟩

theorem executes (all : xs.all valid = true) (ready : Ready h) :
    ∃ t, Ready t ∧ Runs h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨_,ready,.done⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨t,stable,seen⟩ := observe ready x.expected .absent
    obtain ⟨u,last,more⟩ := ih all.2 stable
    exact ⟨u,last,.next (checked_iff.mp all.1) seen more⟩

def approved (xs : Program) := decide (xs ≠ []) && xs.all valid

def Passes (xs : Program) :=
  xs ≠ [] ∧ ∀ h, Ready h → ∃ t, Ready t ∧ Runs h xs t

theorem approved_iff : approved xs = true ↔ Passes xs := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun ok => ⟨ok.1,fun _ ready => executes ok.2 ready⟩,fun ok => ⟨ok.1,?_⟩⟩
  obtain ⟨_,_,run⟩ := ok.2 _ (UriReject.ready .property)
  exact run.checks

end JsProof.Test262.UriLiteral
