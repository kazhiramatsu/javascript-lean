import Test262ErrorReceiverBagRealm

/-! An inherited writable name becomes a fresh enumerable own field.
Updating the existing message leaves it non-enumerable. The probe runs
only while collecting the final key, before any destination write. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ErrorReceiverBag
open Values Objects
open Objects.Properties (defineProperty defineProperties DefinesMany)
open EnumerateOwnFlag (fresh)

structure Program where
  message : Text
  value : Nat
  prop : Text
  expected : Bool
  deriving Repr,Lean.ToExpr

def Program.k (p : Program) := Key.string p.prop

def start (p : Program) : Memory :=
  ⟨(origin p.message).heap.nodes ++ [fresh,values p.value,{prototype := some 1},
    attributes 20],[]⟩

def setup (p : Program) : Option Memory := do
  let d ← PlainReceiver.wrote ArraySize.inert (start p) 17 (key "description") (.object 19) 4
  let m ← PlainReceiver.wrote ArraySize.inert d 17 (key "message") (.object 19) 4
  PlainReceiver.wrote ArraySize.inert m 17 (key "name") (.object 19) 4

def Written (h : Memory) (k : Key) (t : Memory) :=
  Set ArraySize.inert h 17 k (.object 19) (.object 17) 4 (.normal true,t)

def Prepared (p : Program) (h : Memory) :=
  ∃ d m, Written (start p) (key "description") d ∧ Written d (key "message") m ∧
    Written m (key "name") h

theorem setup_iff {p : Program} {h} : setup p = some h ↔ Prepared p h := by
  constructor
  · intro ok
    unfold setup at ok
    obtain ⟨d,did,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨m,msg,ok⟩ := Assign.bind_some_iff.mp ok
    exact ⟨d,m,PlainReceiver.wrote_iff.mp did,PlainReceiver.wrote_iff.mp msg,
      PlainReceiver.wrote_iff.mp ok⟩
  · rintro ⟨d,m,did,msg,named⟩
    unfold setup
    exact Assign.bind_some_iff.mpr ⟨d,PlainReceiver.wrote_iff.mpr did,
      Assign.bind_some_iff.mpr ⟨m,PlainReceiver.wrote_iff.mpr msg,
        PlainReceiver.wrote_iff.mpr named⟩⟩

def projected (p : Program) (o : Object) : Bool :=
  let d := some (Descriptor.data (number p.value) false false false)
  decide (o.own (key "description") = d) && decide (o.own (key "name") = d) &&
    decide (o.own (key "message") = none) &&
    decide (o.own p.k = some (.data (.primitive .undef) false false false))

def observe (p : Program) : Option Bool := do
  let z ← setup p
  let (.normal a,h) ← defineProperty .object (handler 20) z 4 (.object 17)
    p.k (.object 21) | none
  guard (decide (a = .object 17))
  let (.normal b,t) ← defineProperties (handler 20) h 4 18 17 | none
  let o ← t.node 18
  return decide (b = .object 18) &&
    decide (inspect h (.object 17) = some (.normal p.expected,h)) &&
    decide (t.extra = [(.object 17,p.expected)]) && projected p o

def check (p : Program) := decide (observe p = some true)

def Verified (p : Program) :=
  ∃ z h t o,
    initial.invoke "Error" true (.given p.message) = some (.object 17,origin p.message) ∧
    Prepared p z ∧
    defineProperty .object (handler 20) z 4 (.object 17) p.k (.object 21) =
      some (.normal (.object 17),h) ∧
    HasInstance.ResultOf instanceOps h (.object 3) (.object 17) (.normal p.expected,h) ∧
    DefinesMany (handler 20) h 4 18 17 (.normal (.object 18),t) ∧
    t.extra = [(.object 17,p.expected)] ∧ t.node 18 = some o ∧ projected p o = true

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  have result := of_decide_eq_true ok
  unfold observe at result
  obtain ⟨z,prepared,result⟩ := Assign.bind_some_iff.mp result
  obtain ⟨⟨a,h⟩,installed,step⟩ := Assign.bind_some_iff.mp result
  cases a with
  | normal x =>
    obtain ⟨first,step⟩ := DescriptorScripts.guard_then.mp step
    obtain ⟨⟨b,t⟩,defined,step⟩ := Assign.bind_some_iff.mp step
    cases b with
    | normal y =>
      obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp step
      obtain ⟨tests,own⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
      obtain ⟨tests,events⟩ := Bool.and_eq_true_iff.mp tests
      obtain ⟨second,read⟩ := Bool.and_eq_true_iff.mp tests
      rw [of_decide_eq_true first] at installed
      rw [of_decide_eq_true second] at defined
      exact ⟨z,h,t,o,(created p.message).1,setup_iff.mp prepared,installed,
        HasInstance.run_iff.mp (of_decide_eq_true read),Objects.Properties.defineProperties_iff.mp defined,
        of_decide_eq_true events,node,own⟩
    | _ => cases step
  | _ => cases step

end JsProof.Test262.ErrorReceiverBag
