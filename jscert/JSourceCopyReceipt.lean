import JSourceCopyBound

/-! Bind the same transfer, edits and asserted destination to two
    interpretations of the string wrapper. The source and the list
    seen by Get are distinct parameters. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (OutcomeOf Executes)
variable {cfg : Concrete.Input} {cx : Typed.E .t_execution_ctx}
  {start : Nat} {seen : Text} {xs : ByteConversions.Column}

theorem StringCopy.Begins.reset (begins : StringCopy.Begins a k str d o start)
    (simple : StringCopy.Simple a.offset) : d.before = TypedSetPrimitive.initial := by
  have set : (ops k a.before.length).toNumber TypedSetPrimitive.initial a.offset =
      some (.normal d.number,d.before) := begins.prior.convert
  rcases simple with eq | ⟨n,eq⟩
  · rw [eq] at set
    change some (Completion.normal Number.nan,TypedSetPrimitive.initial) = _ at set
    exact congrArg Prod.snd (Option.some.inj set.symm)
  rw [eq,StringCopy.number] at set
  exact congrArg Prod.snd (Option.some.inj set.symm)

theorem StringCopy.Begins.bridge (begins : StringCopy.Begins a k str d o start)
    (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx) :
    StringBox.Bridge cfg cx str d.before d.boxed d.src o := by
  have box : TypedSetPrimitive.toObject d.before a.source =
      some (.normal d.src,d.boxed) := begins.prior.box
  rw [begins.source] at box
  exact StringBox.bridge cfg cx box begins.wrapper

structure StringCopy.Receipt (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx)
    (k : Family) (a : Task) (str seen : Text)
    (d : StringCopy.Plan) (o : Object) (start : Nat)
    (z : Memory) (xs : ByteConversions.Column) : Prop where
  begins : StringCopy.Begins a k str d o start
  checked : a.before.length ≤ 10 ∧ StringCopy.Simple a.offset
  view : StringBox.Bridge cfg cx str d.before d.boxed d.src o
  events : StringCopy.Trace k a.before.length start d.src 0 seen d.boxed z
  count : seen.length = str.length
  claimed : a.expected = .cells xs
  result : OutcomeOf k a (.cells xs) ⟨.result,.normal,z⟩

theorem StringCopy.receipt (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx)
    (source : a.source = .primitive (.text str))
    (checked : a.before.length ≤ 10 ∧ StringCopy.Simple a.offset)
    (executed : Executes k a a.expected) :
    ∃ d o start z xs, StringCopy.Receipt cfg cx k a str str d o start z xs := by
  obtain ⟨⟨site,status,z⟩,result⟩ := executed
  cases claim : a.expected with
  | typeError =>
    rw [claim] at result
    have bad := result.rejected.2.2.1
    rw [source] at bad
    rcases bad with eq | eq <;> cases eq
  | cells xs =>
    rw [claim] at result
    have ended := result.returned
    have final : site = .result := ended.1
    have normal : status = .normal := ended.2.1
    subst site status
    obtain ⟨d,o,start,begins,trace⟩ := (StringCopy.read_iff source).mp result.machine
    exact ⟨d,o,start,z,xs,begins,checked,begins.bridge cfg cx,trace,rfl,claim,result⟩

variable (r : StringCopy.Receipt cfg cx k a str seen d o start z xs)
include r

theorem StringCopy.Receipt.same : seen = str :=
  r.begins.identify r.events r.count

theorem StringCopy.Receipt.fresh :
    d.before = TypedSetPrimitive.initial ∧ d.src = TypedSetPrimitive.initial.nodes.length ∧
    z.node d.src = some o ∧ z.extra.data.boxed = some (d.src,.primitive (.text str)) ∧
    z.extra.detached = false ∧ z.extra.edits.length = seen.length ∧
    TypedSetStore.image a.before z.extra.edits = xs := by
  obtain ⟨nodes,live,data,size,_⟩ := r.events.frame r.begins.live
  have kept : z.extra.data.boxed = some (d.src,.primitive (.text str)) := by
    rw [data,r.begins.wrapper.saved]
    rfl
  have claimed : z.extra.data.boxed = some (TypedSetPrimitive.initial.nodes.length,a.source) :=
    r.result.returned.2.2.2.1
  rw [r.begins.source] at claimed
  have addr : d.src = TypedSetPrimitive.initial.nodes.length :=
    congrArg Prod.fst (Option.some.inj (kept.symm.trans claimed))
  have reset := r.begins.reset r.checked.2
  refine ⟨reset,addr,?_,kept,live,?_,r.result.returned.2.2.2.2⟩
  · rw [Heap.node,nodes]
    exact r.begins.wrapper.node
  rw [size,r.begins.wrapper.saved,reset]
  exact Nat.zero_add _

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.Begins.reset
#print axioms JsProof.JSCert.Source.StringCopy.Begins.bridge
#print axioms JsProof.JSCert.Source.StringCopy.receipt
#print axioms JsProof.JSCert.Source.StringCopy.Receipt.same
#print axioms JsProof.JSCert.Source.StringCopy.Receipt.fresh
