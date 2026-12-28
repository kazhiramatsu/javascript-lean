import Test262ArraySizeOrderConvert

/-!
Successful comparison with the expected TypeError or false requires
normal internal refusal. An exception in a callback cannot stand in
for the refusal, even when that exception also has type TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

def Method.fields : Method → Fields
  | .exotic _ => {value:=some (.object source)}
  | .ordinary .. => SetLength.requested (.object source)

def Method.request (first : Bool) : Method → Request
  | .exotic _ => if first then .assign true (.object source) else .reflect (.object source)
  | .ordinary .. => .define (if first then .object else .reflect) (.object writableDesc)

def expected (first : Bool) : Objects.Completion V :=
  if first then .typeError else .normal (.primitive (.flag false))

def beginCall (m : Method) (h : Memory) : Option Memory := do
  match m with
  | .exotic _ =>
    let o ← h.node h.extra.receiver
    let some (.data _ true false false) := o.own lengthKey | none
    return h
  | .ordinary .. =>
    let (.normal d,t) ← Objects.Properties.toDescriptor (methods m).descriptor h
      h.nodes.length (.object writableDesc) | none
    guard (decide (d = m.fields))
    return t

def attempt (m : Method) (h : Memory) : Option Memory := do
  let start ← beginCall m h
  let (x,t) ← trigger m start
  let (y,u) ← trigger m t
  let (.normal false,z) ← SetLength.commit rangeProto h.extra.receiver m.fields x y u | none
  return z

variable {m : Method} {h start t u z : Memory}

theorem entered (began : beginCall m h = some start)
    (done : Applied (numbers m) rangeProto h.extra.receiver m.fields start (.normal false,z))
    (first : Bool) :
    Invoked (methods m) h.extra.receiver (m.request first) h (expected first,z) := by
  refine ⟨(.normal false,z),?_,?_⟩
  · cases m with
    | exotic n =>
      obtain ⟨o,node,run⟩ := unpack began
      cases desc : o.own lengthKey with
      | none => rw [desc] at run;cases run
      | some d =>
        rw [desc] at run
        cases d with
        | accessor => cases run
        | data _ w e c =>
          cases w <;> cases e <;> cases c <;> cases run
          have set : SetLength.Sets (methods (.exotic n)) h.extra.receiver (.object source) h
              (.normal false,z) := .write node desc done
          cases first <;> exact set
    | ordinary inc skip =>
      obtain ⟨⟨status,t⟩,read,run⟩ := unpack began
      cases status with
      | normal d =>
        obtain ⟨_,same,eq⟩ := unpack run
        cases eq
        cases of_decide_eq_true (guarded same)
        exact Outcome.Follows.normal read done
      | _ => cases run
  · cases first <;> cases m <;> rfl

structure Refusal (m : Method) (h z : Memory) : Prop where
  converts : ∃ start x t y u, beginCall m h = some start ∧
    Called m start x t ∧ Called m t y u ∧
    SetLength.Commits rangeProto h.extra.receiver m.fields x y u (.normal false,z)
  response : ∀ first, Invoked (methods m) h.extra.receiver (m.request first) h (expected first,z)

theorem refused (ok : attempt m h = some z) : Refusal m h z := by
  obtain ⟨start,prep,ok⟩ := unpack ok
  obtain ⟨⟨x,t⟩,one,ok⟩ := unpack ok
  obtain ⟨⟨y,u⟩,two,ok⟩ := unpack ok
  obtain ⟨⟨status,w⟩,commit,ok⟩ := unpack ok
  have first := converted one
  have second := converted two
  cases status with
  | normal b =>
    cases b <;> cases ok
    have endResult := SetLength.commit_iff.mp commit
    refine ⟨⟨_,_,_,_,_,prep,first,second,endResult⟩,entered prep ?_⟩
    rw [SetLength.Applied,show m.fields.value = some (.object source) from by cases m <;> rfl]
    exact .normal first.number (.normal second.number endResult)
  | _ => cases ok

theorem Refusal.read_after (ok : Refusal m h z) :
    ∃ start x t y u o n w final, beginCall m h = some start ∧
      Called m start x t ∧ Called m t y u ∧ SetLength.compare x y = true ∧
      u.node h.extra.receiver = some o ∧ lengthOf o = some (n,w) ∧
      changeSize o n w m.fields (RegExpSplit.uint x) = (false,final) ∧
      z = u.setNode h.extra.receiver final := by
  obtain ⟨start,x,t,y,u,ready,first,second,last⟩ := ok.converts
  generalize eq : (Objects.Completion.normal false,z) = out at last
  cases last with
  | rangeError => cases eq
  | @resized o n w same node size =>
    have answer : (changeSize o n w m.fields (RegExpSplit.uint x)).1 = false :=
      congrArg (fun r => match r with
        | Objects.Completion.normal b => b
        | _ => true) (congrArg Prod.fst eq.symm)
    refine ⟨_,_,_,_,_,_,_,_,_,ready,first,second,same,node,size,?_,congrArg Prod.snd eq⟩
    rw [← answer]
end JsProof.Test262.ArraySizeOrder
