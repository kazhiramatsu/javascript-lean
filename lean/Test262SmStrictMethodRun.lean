import Test262SmStrictMethodArray

/-!
The two property reads use different transient objects, but the result in slot one is the original primitive. The containing Script's mode controls the assignment only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictMethod
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (same assignment props realm)
open SmStrictReceiver (Frame recv)



def start : Store := (initial.allocate (Arrays.build (some 0) 0 [])).2

def perform (m : Bool) (p : Program) : Option Store := do
  let a ← put m start
  let h ← lookup a p.receiver
  let (self,t) ← recv true h .strict (string p.receiver) .direct
  guard (decide (self = string p.inner))
  let .primitive (.text s) := self | none
  returned t s p.outer

structure Executes (m : Bool) (p : Program) (a h z : Store) : Prop where
  assigned : Assignment.Executes (write m) start (.normal method,a)
  call : Lookup a p.receiver h
  frame : Frame true h (string p.receiver) (string p.inner) h
  result : Returned h z p.inner p.outer (string p.inner)

theorem executed {m p z} (ok : perform m p = some z) :
    ∃ a h, Executes m p a h z := by
  obtain ⟨a,put,ok⟩ := unpack ok
  obtain ⟨h,methodRead,ok⟩ := unpack ok
  obtain ⟨⟨self,t⟩,entry,ok⟩ := unpack ok
  obtain ⟨_,guardValue,ok⟩ := unpack ok
  have eq : self = string p.inner := of_decide_eq_true (guarded guardValue)
  rw [eq] at entry ok
  have frame := SmStrictReceiver.recv_iff.mp entry
  have sameHeap := frame.exact.2
  rw [sameHeap] at frame ok
  exact ⟨a,_,installed put,looked methodRead,frame,sent ok⟩

theorem Executes.no_writeback {m p a h z} (ok : Executes m p a h z) :
    string p.outer = string p.receiver ∧
      ∃ u o i j, Boxing.New a o i h ∧ Boxing.New (factory.reserve h) o j u ∧ i ≠ j := by
  have eq := ok.frame.exact.1
  obtain ⟨u,second,_⟩ := ok.result.result
  have e : p.inner = p.receiver :=
    Values.Datum.text.inj (Objects.Value.primitive.inj eq)
  rw [e] at second
  obtain ⟨i,j,o,first,new,ne⟩ := distinct ok.call second
  exact ⟨ok.result.value.trans eq,u,o,i,j,first,new,ne⟩

def approved m p := (perform m p).isSome

def Runs m p := ∃ z, perform m p = some z ∧ ∃ a h, Executes m p a h z

theorem approved_iff {m p} : approved m p = true ↔ Runs m p := by
  unfold approved
  constructor
  · intro ok
    cases step : perform m p with
    | none => rw [step] at ok;cases ok
    | some z => exact ⟨_,step,executed step⟩
  · rintro ⟨z,step,_⟩
    rw [step];rfl

end JsProof.Test262.SmStrictMethod
