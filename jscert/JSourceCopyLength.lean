import JSourceCopyOpen

/-! Get the wrapper's own length, then ToNumber and ToLength.
    Establish an exact count and successful bounds check before
    extracting any source characters from the transfer. -/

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
abbrev StringCopy.Plan := StringCopy.Opening TypedSetPrimitive.State
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}


theorem StringCopy.has_fuel {S : Type} {t : Heap S} (bound : t.node i = some o) :
    ∃ n, t.nodes.length = n+1 := by
  rw [Heap.node] at bound
  cases eq : t.nodes with
  | nil => rw [eq] at bound; cases i <;> cases bound
  | cons _ xs => exact ⟨xs.length,rfl⟩

theorem StringCopy.length_get (box : StringBox.Wrapper h str i t o)
    (call : Calls TypedSetPrimitive.State) :
    Get call t i lengthKey (.object i) t.nodes.length
      (.normal (.primitive (.number (Number.ofNat str.length))),t) := by
  obtain ⟨n,fuel⟩ := StringCopy.has_fuel box.node
  rw [fuel]
  exact box.length call n

theorem StringCopy.number (k : Family) (len : Nat) (t : Memory) (x : Number) :
    (ops k len).toNumber t (.primitive (.number x)) = some (.normal x,t) := by rfl

theorem StringCopy.read_size (box : StringBox.Wrapper d.before str d.src d.boxed o)
    (run : StringCopy.Done a.context (ops k len) d.boxed
      (.getLength d.dst d.limit d.offset d.src) z) :
    StringCopy.Done a.context (ops k len) d.boxed
      (.range d.dst d.limit d.offset (.ordinary d.src) str.length) z := by
  let n := Number.ofNat str.length
  have read := StringCopy.known (op := .get d.src lengthKey)
    (phase := .getLength) (k := .length d.dst d.limit d.offset d.src)
    (x := .primitive (.number n)) (t := d.boxed)
    rfl rfl (StringCopy.length_get box _) run
  have cast := StringCopy.known (op := .number (.primitive (.number n)))
    (phase := .length) (k := fun x => .range d.dst d.limit d.offset (.ordinary d.src)
      (toLength (truncate x))) (x := n) (t := d.boxed)
    rfl rfl (StringCopy.number k len d.boxed n) read
  have small : str.length ≤ ArraySearch.limit :=
    Nat.le_trans (StringBox.domain box).size (by decide)
  rw [show toLength (truncate n) = str.length from ArraySearch.length_nat small] at cast
  exact cast

theorem StringCopy.position (run : StringCopy.Done a.context (ops k len) d.boxed
    (.range d.dst d.limit d.offset (.ordinary d.src) str.length) z) :
    ∃ start, d.offset = some start ∧ str.length + start ≤ d.limit.length ∧
      StringCopy.Done a.context (ops k len) d.boxed (.read d.dst start d.src 0 str.length) z := by
  have go := StringCopy.jump
    (q := TypedArrays.Transfer.choose d.dst d.limit d.offset (.ordinary d.src) str.length) rfl rfl run
  cases eq : d.offset with
  | none =>
    rw [eq] at go
    cases (StringCopy.finished go).1
  | some n =>
    rw [eq,TypedArrays.Transfer.choose] at go
    by_cases bad : str.length + n > d.limit.length
    · rw [ite_eq_left bad] at go; cases (StringCopy.finished go).1
    rw [ite_eq_right bad] at go
    exact ⟨n,rfl,Nat.le_of_not_gt bad,go⟩

theorem StringCopy.inspected (openings : StringCopy.Opened a.context (ops k a.before.length)
    TypedSetPrimitive.initial d) :
    d.dst = targetId ∧ d.before.extra.detached = false ∧ d.limit.length = a.before.length := by
  have live := openings.inspect
  change (if d.dst = targetId ∧ d.before.extra.detached = false then
    some (Info.mk a.before.length (TypedSetGate.isBig k)) else none) = some d.limit at live
  split at live
  next ok =>
    have eq := Option.some.inj live
    exact ⟨ok.1,ok.2,congrArg Info.length eq.symm⟩
  next => cases live

structure StringCopy.Begins (a : Task) (k : Family) (str : Text)
    (d : StringCopy.Plan) (o : Object) (start : Nat) : Prop where
  source : a.source = .primitive (.text str)
  prior : StringCopy.Opened a.context (ops k a.before.length) TypedSetPrimitive.initial d
  wrapper : StringBox.Wrapper d.before str d.src d.boxed o
  atOffset : d.offset = some start
  fit : str.length + start ≤ a.before.length

theorem StringCopy.begin (source : a.source = .primitive (.text str))
    (run : StringCopy.Done a.context (ops k a.before.length) TypedSetPrimitive.initial .start z) :
    ∃ d o start, StringCopy.Begins a k str d o start ∧
      StringCopy.Done a.context (ops k a.before.length) d.boxed
        (.read d.dst start d.src 0 str.length) z := by
  have ordinary : typed (ops k a.before.length).has a.context.source = none := by
    change typed _ a.source = none
    rw [source]; rfl
  obtain ⟨d,prior,rest⟩ := StringCopy.opened ordinary run
  have box : TypedSetPrimitive.toObject d.before a.source = some (.normal d.src,d.boxed) := prior.box
  rw [source] at box
  obtain ⟨o,wrapper⟩ := TypedSetPrimitive.boxed (by simp [TypedSetPrimitive.prototype]) box
  obtain ⟨start,atOffset,fit,tail⟩ := StringCopy.position (str := str)
    (StringCopy.read_size wrapper rest)
  rw [(StringCopy.inspected prior).2.2] at fit
  exact ⟨d,o,start,⟨source,prior,wrapper,atOffset,fit⟩,tail⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.has_fuel
#print axioms JsProof.JSCert.Source.StringCopy.length_get
#print axioms JsProof.JSCert.Source.StringCopy.number
#print axioms JsProof.JSCert.Source.StringCopy.read_size
#print axioms JsProof.JSCert.Source.StringCopy.position
#print axioms JsProof.JSCert.Source.StringCopy.inspected
#print axioms JsProof.JSCert.Source.StringCopy.begin
