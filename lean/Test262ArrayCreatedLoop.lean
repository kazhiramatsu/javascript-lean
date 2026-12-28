import Test262ArrayCreatedUpdates

/-!
The for-in observer binds prop successively and only writes true to
the local flag. The array and its prototype chain are unchanged. A
successful observation is independent of the enumeration order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open Compound.ArithmeticNumber (sum product quotient remainder)

def own (o : Object) (name : Text) : Bool :=
  OwnCheck.Probe.answer .hasOwnProperty (o.own (.string name))

def marked (o : Object) (needle : Text) : List Text → Bool
  | [] => false
  | x::xs => ((own o x && decide (x = needle)) || marked o needle xs)

def loop (h : Memory) (i : ObjectId) (name : Text) : Option Memory := do
  let o ← h.node i
  guard (checkedField h i (key "hasOwnProperty") (.object ArrayHolder.ownId))
  let (keys,t) ← ForIn.run ForIn.still 64 h (ForIn.start i)
  guard (marked o name keys)
  return t

variable {h t : Memory} {i : ObjectId} {o : Object} {k : Text} {ks : List Text}

theorem own_call (hit : h.node i = some o) (name : Text) :
    OwnCheck.Probe.Checked ArrayHolder.conversion Symbols.Constant.toPrimitive.id
      (fun _ _ => true) .hasOwnProperty (.object i) (.primitive (.text name)) h
        (.normal (flag (own o name)),h) := by
  apply OwnCheck.Probe.object_result (k:=.string name) rfl _ hit
  exact OwnCheck.Probe.toKey_iff.mp rfl

theorem marked_iff : marked o k ks = true ↔ own o k = true ∧ k ∈ ks := by
  induction ks with
  | nil =>
    constructor
    · intro bad
      cases bad
    · intro bad
      cases bad.2
  | cons x xs ih =>
    rw [marked,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨ok,rfl⟩ | ⟨ok,rest⟩)
      · exact ⟨ok,.head _⟩
      · exact ⟨ok,.tail _ rest⟩
    · rintro ⟨ok,mem⟩
      cases mem with
      | head => exact .inl ⟨ok,rfl⟩
      | tail _ m => exact .inr ⟨ok,m⟩

theorem order_independent {other : List Text} (same : ∀ x, x ∈ ks ↔ x ∈ other) :
    marked o k ks = true ↔ marked o k other = true := by
  rw [marked_iff,marked_iff,same k]

def Observed (h : Memory) (i : ObjectId) (k : Text) : Prop :=
  ∃ o d ks, h.node i = some o ∧ o.own (.string k) = some d ∧ d.enumerable = true ∧
    Get IteratorCells.invoke h i (key "hasOwnProperty") (.object i)
      h.nodes.length (.normal (.object ArrayHolder.ownId),h) ∧
    ForIn.Walk ForIn.still h (ForIn.start i) ks h ∧ ks.Nodup ∧ k ∈ ks ∧
    ∀ name ∈ ks, OwnCheck.Probe.Checked ArrayHolder.conversion Symbols.Constant.toPrimitive.id
      (fun _ _ => true) .hasOwnProperty (.object i) (.primitive (.text name)) h
        (.normal (flag (own o name)),h)

theorem enumerated (ok : loop h i k = some t) : t = h ∧ Observed h i k := by
  obtain ⟨o,node,rest⟩ := unpack ok
  obtain ⟨_,fn,rest⟩ := unpack rest
  obtain ⟨⟨names,_⟩,run,rest⟩ := unpack rest
  obtain ⟨_,yes,done⟩ := unpack rest
  cases done
  obtain ⟨rfl,once,exactly⟩ := ForIn.enumeration run
  obtain ⟨prop,mem⟩ := marked_iff.mp (guarded yes)
  obtain ⟨_,_,d,path,enum⟩ := (exactly k).mp mem
  unfold own at prop
  cases found : o.own (.string k) with
  | none => rw [found] at prop;cases prop
  | some d =>
    have hit := Search.own (n:=0) node found
    cases hit.deterministic path
    exact ⟨rfl,o,d,names,node,found,enum,checked_get (guarded fn),ForIn.sound run,
      once,mem,fun name _ => own_call node name⟩
end JsProof.Test262.ArrayCreated
