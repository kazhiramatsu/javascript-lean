import Test262IntlUnboxMessages
import Test262BigIntMethodValue
import Test262BoxedBrand
import ObjectAssignBox
import Test262IntlRangeErrorsSetup

/-!
Brand gates for three locale methods. Invalid inputs exit before option work or user coercion. A freshly constructed Number box stores the original binary64 value. The boxed and unboxed methods enter the identical formatting continuation for every Number, including NaN and both zeros.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnbox
open Values Objects


open BoxedBrand (Slots unbox ThisValue)
open Intl.Options (field)

variable {A : Type}
def numeric (ss : Slots) (x : V) (render : Number → Objects.Completion A) :=
  match unbox .number ss x with
  | some (.number n) => render n
  | _ => .typeError

def gate (t : Test) (x : V) (h : World) (proceed : V → World → Outcome Trace A) :
    Outcome Trace A :=
  match t with
  | .big =>
    match BigIntMethod.brand (.direct x) with
    | some (some z) => proceed (.primitive (.big z)) h
    | _ => (.typeError,h)
  | .number =>
    match unbox .number [] x with
    | some (.number n) => proceed (.primitive (.number n)) h
    | _ => (.typeError,h)
  | .text =>
    if Strings.nullish x then (.typeError,h)
    else proceed x h

def wrong (t : Test) (x : Item) : Bool :=
  match t,x with
  | .big,_ => true
  | .number,.five | .number,.nan | .number,.infinity | .number,.decimal => false
  | .number,_ => true
  | .text,.null | .text,.undef => true
  | .text,_ => false

def Rejected (t : Test) (x : V) (h : World) :=
  ∀ (A : Type) (proceed : V → World → Outcome Trace A), gate t x h proceed = (.typeError,h)

theorem rejected {t x} (ok : wrong t x = true) (sym h) : Rejected t (x.value sym) h := by
  intro A next
  cases t <;> cases x <;> first | rfl | cases ok

def raw (n : Number) : V := .primitive (.number n)
def ctor := ({}:Object).put (field "prototype") (.data (.object 1) false false false)
def origin : Heap Slots := ⟨[{}, {prototype:=some 0}, ctor],[]⟩
def remember (ss : Slots) (id : ObjectId) (x : V) :=
  match x with
  | .primitive d => (id,d)::ss
  | _ => ss

def boxed (n : Number) : Heap Slots :=
  ⟨origin.nodes ++ [{prototype:=some 1}],[(3,.number n)]⟩

structure Same (n : Number) : Prop where
  prototypeRead : ∀ call, Get call origin 2 (field "prototype") (.object 2) 1
    (.normal (.object 1),origin)
  convert : codec.asNumber (raw n) = some (.normal n)
  create : Assign.freshBox (fun _ => some 1) remember origin (raw n) =
    some (.normal 3,boxed n)
  fresh : origin.node 3 = none
  direct : ThisValue .number [] (raw n) (.number n)
  wrapper : ThisValue .number (boxed n).extra (.object 3) (.number n)
  setup : IntlRangeErrors.Setup.Prepared .number
  identical : ∀ (A : Type) (f : Number → Objects.Completion A),
      numeric [] (raw n) f = f n ∧ numeric (boxed n).extra (.object 3) f = f n

theorem same (n : Number) : Same n :=
  ⟨fun _ => ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩,rfl,rfl,rfl,.direct rfl,
    .boxed (BoxedBrand.private_slot _ _ _) rfl,IntlRangeErrors.Setup.prepared _,fun _ _ => ⟨rfl,rfl⟩⟩

end JsProof.Test262.IntlUnbox
