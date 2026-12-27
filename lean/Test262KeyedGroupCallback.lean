import Test262KeyedGroupIterator

/-!
Direct callbacks receive the exact arguments list. A missed assertion
poisons the execution even if the caller expects a Test262Error. The
this probe is accepted only with the separate strict profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)

def succeed (h : Memory) (v : V) : Response := (.normal v,h)

def inc (h : Memory) := {h with extra := {h.extra with calls := h.extra.calls+1}}

def coerceCall (x : Exercise) (h : Memory) (self : V) : Response :=
  let t := {h with extra := {h.extra with conversions := h.extra.conversions+1}}
  match self with
  | .object i =>
    if h.extra.failedKey = some i then raise t else
    match x.object with
    | none => bad t
    | some c =>
      if h.extra.ref = some i then
        succeed (if c.count then inc t else t) (.primitive c.value)
      else bad t
  | _ => bad t

def argumentCheck (h : Memory) (v i : V) (args : List V) (arity : Datum) : Option Unit := do
  guard (decide (num args.length = .primitive arity))
  guard (decide (i = num h.extra.visits))
  let .object a := h.extra.input | none
  KeyedTable.verifyRead (project h) a (Assign.indexKey h.extra.visits) v

def body (h : Memory) (self : V) (args : List V) (v i : V) : Body → Response
  | .identity => succeed h v
  | .length => match v with
    | .primitive (.text s) => succeed h (num s.length)
    | _ => bad h
  | .parity yes no => match v with
    | .primitive (.number n) =>
      match Compound.ArithmeticNumber.remainder n (.ofNat 2) with
      | some r => succeed h (.primitive (if r.isZero then yes else no))
      | none => bad h
    | _ => bad h
  | .less right yes no => match v with
    | .primitive (.text s) =>
      succeed h (.primitive (if BinaryScript.textLess s right then yes else no))
    | _ => bad h
  | .constant e => match eval h.extra.ref e with
    | some r => succeed h r
    | none => bad h
  | .inspectThis d r => if self = .primitive d then succeed (inc h) (.primitive r) else bad h
  | .inspectArgs d r =>
    if (argumentCheck h v i args d).isSome then succeed (inc h) (.primitive r) else bad h
  | .fail => raise h
  | .badKey =>
    let (id,t) := h.allocate objectKey
    succeed {t with extra := {t.extra with failedKey := some id}} (.object id)
  | _ => bad h

def callback (x : Exercise) (h : Memory) (self : V) (args : List V) : Response :=
  match args with
  | [v,i] =>
    let (r,t) := body h self args v i x.callback
    (r,{t with extra := {t.extra with visits := t.extra.visits+1}})
  | _ => bad h

def call (x : Exercise) : Calls Registers := fun fn self args h =>
  if fn = cbFn then callback x h self args
  else if args.isEmpty then
    if fn = keyFn then coerceCall x h self else iteratorCall x.source h fn self
  else bad h

def callable (_ : Memory) (fn : ObjectId) : Bool :=
  decide (fn = cbFn ∨ fn = keyFn ∨ fn = valuesFn ∨ fn = nextFn ∨ fn = returnFn)

def hooks (x : Exercise) : Assignment.Closing.Hooks Registers :=
  ⟨call x,callable⟩

theorem checkedArguments {h : Memory} {v i : V} {args : List V} {arity : Datum}
    (ok : argumentCheck h v i args arity = some ()) :
    num args.length = .primitive arity ∧ i = num h.extra.visits ∧
    ∃ a, h.extra.input = .object a ∧
      ClassBoxed.Data (project h) a (Assign.indexKey h.extra.visits) v := by
  obtain ⟨_,first,rest⟩ := unpack ok
  obtain ⟨_,second,last⟩ := unpack rest
  refine ⟨of_decide_eq_true (guarded first),of_decide_eq_true (guarded second),?_⟩
  cases source : h.extra.input <;> rw [source] at last <;> try cases last
  exact ⟨_,rfl,KeyedTable.verify_iff.mp last⟩

theorem body_arity (x : Exercise) (h : Memory) (self : V) (args : List V)
    (ok : (callback x h self args).2.extra.poison = false) :
    args.length = 2 := by
  cases args with
  | nil => cases ok
  | cons _ more =>
    cases more with
    | nil => cases ok
    | cons _ tail => cases tail <;> first | rfl | cases ok

theorem returnThis {h : Memory} {self v i : V} {d r : Datum}
    (ok : (body h self [v,i] v i (.inspectThis d r)).2.extra.poison = false) :
    self = .primitive d := by
  by_cases eq : self = .primitive d
  · exact eq
  · rw [body,ite_eq_right eq] at ok;cases ok
end JsProof.Test262.KeyedGroup
