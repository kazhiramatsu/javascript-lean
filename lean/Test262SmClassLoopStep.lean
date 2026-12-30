import Test262SmClassLoopConstructor

/-!
The error projection and class projection have disjoint object identities. Preserve callback allocation by iteration for an arrow, and the single hoisted function identity for a forwarding call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLoop
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Classes.Derived (Answer State Why ErrorKind Exit)

open SmIntrinsicError (Kind Checked Ready next)
open TryCatch (World)


def Expect.error : Expect → Option SmIntrinsicError.Kind
  | .result => none
  | .throws k _ => some k

inductive Callee where
  | arrow (allocation : Nat)
  | function
  deriving DecidableEq

def supplied (i : Nat) : Expect → Option Callee
  | .result => none
  | .throws _ .arrow => some (.arrow i)
  | .throws _ .intermediate => some .function

theorem allocations {i j} (k) (ne : i ≠ j) :
    supplied i (.throws k .arrow) ≠ supplied j (.throws k .arrow) ∧
    supplied i (.throws k .intermediate) = supplied j (.throws k .intermediate) :=
  ⟨fun eq => ne (Callee.arrow.inj (Option.some.inj eq)),rfl⟩

structure Snapshot where
  frame : State
  errors : World
  last : V

def beginLoop : Snapshot := ⟨initial,HarnessSelf.initial,.undef⟩
def Snapshot.Valid (s : Snapshot) := s.frame.self = none ∧ Ready s.errors
theorem valid : beginLoop.Valid := ⟨rfl,SmIntrinsicError.initial⟩

def Snapshot.next (s : Snapshot) (b : Body) : Snapshot :=
  let errors := match errorOf b with
    | none => s.errors
    | some k => SmIntrinsicError.next k s.errors
  let last := match answer s.frame b with
    | .object i => Objects.Value.object i
    | .exception _ => .undef
  ⟨after s.frame b,errors,last⟩

theorem Snapshot.Valid.next {s} (ok : Valid s) (b : Body) : (s.next b).Valid := by
  refine ⟨(ran ok.1 b).receiver,?_⟩
  cases b <;> first
    | exact ok.2
    | exact ok.2.after .reference
    | exact ok.2.after .typeError

-- A thrown result propagates through either callback before the
-- assertion can match. A plain NewExpression instead retains its value.
inductive Delivered (i : Nat) (h : World) :
    Expect → Answer → V → World → Prop where
  | returns : Delivered i h .result (.object n) (.object n) h
  | catches : supplied i (.throws k via) = some f →
    Checked k h t → Delivered i h (.throws k via) (.exception why) .undef t

structure Step (p : Program) (i : Nat) (s : Snapshot) : Prop where
  evaluated : Ran s.frame p.body
  matchesKind :
    classify (after s.frame p.body) (answer s.frame p.body) = some p.expect.error
  delivered : Delivered i s.errors p.expect (answer s.frame p.body)
    (s.next p.body).last (s.next p.body).errors

theorem step {p : Program} (ok : errorOf p.body = p.expect.error)
    {s : Snapshot} (ready : s.Valid) (i : Nat) : Step p i s := by
  have executed := ran ready.1 p.body
  refine ⟨executed,(classified executed).trans (congrArg some ok),?_⟩
  have provenance : ∀ why, answer s.frame p.body = .exception why →
      (s.next p.body).last = .undef := by
    intro why eq
    unfold Snapshot.next
    rw [eq]
  cases output : answer s.frame p.body with
  | object j =>
    have tag := classified executed
    rw [output] at tag
    have val : (s.next p.body).last = .object j := by
      unfold Snapshot.next
      rw [output]
    have no : errorOf p.body = none := (Option.some.inj tag).symm
    have noError : (s.next p.body).errors = s.errors := by
      unfold Snapshot.next;rw [no]
    rw [val,noError]
    cases exp : p.expect with
    | result => exact .returns
    | throws k r => rw [no,exp] at ok;cases ok
  | exception why =>
    rw [provenance _ output]
    cases exp : p.expect with
    | result =>
      have impossible := classified executed
      rw [output,ok,exp] at impossible
      simp only [classify] at impossible
      cases h : why.kind (after s.frame p.body).env.h with
      | none => rw [h] at impossible; cases impossible
      | some k => rw [h] at impossible;cases k <;> cases impossible
    | throws k via =>
      have changed : (s.next p.body).errors = next k s.errors := by
        unfold Snapshot.next
        rw [ok,exp];rfl
      rw [changed]
      cases via with
      | arrow => exact .catches (f:=.arrow i) rfl (ready.2.checked k)
      | intermediate => exact .catches (f:=.function) rfl (ready.2.checked k)

theorem Step.exact {p i s} (call : Step p i s) : errorOf p.body = p.expect.error :=
  Option.some.inj ((classified call.evaluated).symm.trans call.matchesKind)

end JsProof.Test262.SmClassLoop
