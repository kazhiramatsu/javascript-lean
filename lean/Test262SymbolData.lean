import Test262SymbolPrototype

/-! §20.4.3.4.1. No conversion of the receiver or property access on
it is performed by ThisSymbolValue. The only successful object branch
reads the receiver's own internal slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.SymbolPrototype
open Objects
open Symbols (Pool Token)
open Values (Text)

inductive ThisSymbolValue (h : World) : Objects.Value → SymbolId → Prop where
  | direct : ThisSymbolValue h (.symbol i) i
  | boxed : slot h j = some i → ThisSymbolValue h (.object j) i

def unbox (h : World) : Objects.Value → Option SymbolId
  | .symbol i => some i
  | .object j => slot h j
  | _ => none

theorem unbox_iff : unbox h x = some i ↔ ThisSymbolValue h x i := by
  constructor
  · intro ok
    cases x with
    | primitive => cases ok
    | symbol => cases ok;exact .direct
    | object => exact .boxed ok
  · intro valid
    cases valid with
    | direct => rfl
    | boxed slot => exact slot

theorem unbox_unique (left : ThisSymbolValue h x i) (right : ThisSymbolValue h x j) : i = j :=
  Option.some.inj ((unbox_iff.mpr left).symm.trans (unbox_iff.mpr right))

theorem prototype_refused (i : SymbolId) : ¬ThisSymbolValue initial (.object protoId) i := by
  intro yes
  cases unbox_iff.mpr yes

-- A Proxy has its own identity. Even a branded target does not
-- supply an internal slot to a different, unbranded receiver.
theorem no_forwarding {receiver : ObjectId} (empty : slot h receiver = none)
    (i : SymbolId) : ¬ThisSymbolValue h (.object receiver) i := by
  intro yes
  have hit := unbox_iff.mpr yes
  rw [unbox,empty] at hit;cases hit

theorem separate (s : SymbolId) (receiver : ObjectId) (distinct : receiver ≠ wrapperId) :
    slot (withBox s) receiver = none := by
  have no : (wrapperId == receiver) = false := Bool.eq_false_iff.mpr
    fun yes => distinct (of_decide_eq_true yes).symm
  simp only [slot,withBox,List.find?_cons,no]
  rfl

def descriptive (d : Option Text) : Text :=
  Assignments.ascii "Symbol(" ++ d.getD [] ++ [41]

theorem no_description : descriptive none = descriptive (some []) := rfl

def describe : Option Text → Objects.Value
  | some t => .primitive (.text t)
  | none => .undef

def response (pool : Pool) (id : SymbolId) : Member → Objects.Value
  | .valueOf | .toPrimitive => .symbol id
  | .description => describe (Symbols.description pool id)
  | .toString => .primitive (.text (descriptive (Symbols.description pool id)))

def call (pool : Pool) (h : World) (m : Member) (x : Objects.Value)
    (_args : List Objects.Value) : Objects.Completion Objects.Value :=
  match unbox h x with
  | some i => .normal (response pool i m)
  | none => .typeError

theorem call_ok {id : SymbolId} (valid : ThisSymbolValue h x id) (m : Member) (pool : Pool)
    (args : List Objects.Value) : call pool h m x args = .normal (response pool id m) := by
  rw [call,unbox_iff.mpr valid]

theorem call_bad (invalid : ∀ i, ¬ThisSymbolValue h x i) (m : Member)
    (pool : Pool) (args : List Objects.Value) : call pool h m x args = .typeError := by
  rw [call]
  cases hit : unbox h x with
  | none => rfl
  | some => exact False.elim (invalid _ (unbox_iff.mp hit))

theorem hint_irrelevant (pool : Pool) (h : World) (x : Objects.Value)
    (args : List Objects.Value) :
    call pool h .toPrimitive x args = call pool h .valueOf x [] := by
  rw [call,call];cases unbox h x <;> rfl

def getterCall (pool : Pool) : Calls Slots := fun fn this args h =>
  if fn = Member.description.id then (call pool h .description this args,h)
  else (.typeError,h)

theorem getter_primitive (pool : Pool) (s : SymbolId) :
    Get (getterCall pool) (withBox s) wrapperId Member.description.key (.symbol s) 2
      (.normal (describe (Symbols.description pool s)),withBox s) :=
  getter s _ _

theorem getter_wrapper (pool : Pool) (s : SymbolId) :
    Get (getterCall pool) (withBox s) wrapperId Member.description.key (.object wrapperId) 2
      (.normal (describe (Symbols.description pool s)),withBox s) :=
  getter s _ _

end JsProof.Test262.SymbolPrototype
