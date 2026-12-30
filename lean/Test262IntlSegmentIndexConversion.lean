import Test262IntlSegmentIndexInputs

/-!
Use actual ordinary property reads, the inherited valueOf returning
its receiver, own conversion methods and the number-hint exotic route.
The local method bodies admit exactly the intended receiver and args.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlSegments (ready)
open GeneratorMeta (ascii fn)
open IntlConstruction (functionProto plain calls)
open Conversion (Operations valueOfKey toStringKey)

def exoticKey := Key.symbol Symbols.Constant.toPrimitive.id
def parent : Object :=
  { properties := [(toStringKey,.data (.object IntlConstruction.toStringId) true false true),
    (valueOfKey,.data (.object 17) true false true)] }

def initial : Store :=
  let h := ((ready.setNode 0 parent).allocate (fn functionProto "valueOf" 0)).2
  let h := (h.allocate (plain.put toStringKey (.fresh (.object 21)))).2
  let h := (h.allocate (plain.put valueOfKey (.fresh (.object 22)))).2
  let h := (h.allocate (plain.put exoticKey (.fresh (.object 23)))).2
  let h := (h.allocate (fn functionProto "toString" 0)).2
  let h := (h.allocate (fn functionProto "valueOf" 0)).2
  (h.allocate (fn functionProto "[Symbol.toPrimitive]" 0)).2

def methods (n : Nat) : Operations Unit where
  get h i k := Objects.get calls h i k (.object i) 2
  callable _ v := match v with
    | .object i => [17,21,22,23].contains i
    | _ => false
  call h method self args :=
    match method,self,args with
    | .object 17,.object 18,[] => some (.normal self,h)
    | .object 21,.object 18,[] => some (.normal (str "-1"),h)
    | .object 22,.object 19,[] => some (.normal (num n),h)
    | .object 23,.object 20,[.primitive (.text hint)] =>
      if hint = ascii "number" then some (.normal IntlSegments.minusOne,h) else none
    | _,_,_ => none

def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
def ops (n : Nat) : Strings.Ops Unit :=
  ⟨codec,methods n,Symbols.Constant.toPrimitive.id,fun _ _ => none⟩

def convert (n : Nat) := Strings.toNumber (ops n)

structure Ordered (n : Nat) : Prop where
  inherited : Get calls initial 18 valueOfKey (.object 18) 2 (.normal (.object 17),initial)
  first : Conversion.attempt (methods n) initial 18 valueOfKey = some (.normal none,initial)
  thenOwn : Conversion.attempt (methods n) initial 18 toStringKey =
    some (.normal (some (str "-1")),initial)
  string : Conversion.Exotic.Converts (methods n) Symbols.Constant.toPrimitive.id initial
    (some .number) (.object 18) (.normal (str "-1"),initial)
  number : Conversion.Exotic.Converts (methods n) Symbols.Constant.toPrimitive.id initial
    (some .number) (.object 19) (.normal (num n),initial)
  selected : Get calls initial 20 exoticKey (.object 20) 2 (.normal (.object 23),initial)
  exotic : Conversion.Exotic.Converts (methods n) Symbols.Constant.toPrimitive.id initial
    (some .number) (.object 20) (.normal IntlSegments.minusOne,initial)
  wrongHint : (methods n).call initial (.object 23) (.object 20) [str "string"] = none

theorem ordered (n : Nat) : Ordered n := by
  refine ⟨get_iff.mpr ?_,?_,?_,Conversion.Exotic.run_iff.mp ?_,Conversion.Exotic.run_iff.mp ?_,
    get_iff.mpr ?_,Conversion.Exotic.run_iff.mp ?_,?_⟩
  all_goals rfl

def Admitted : V → Prop
  | .object j => j = 18 ∨ j = 19 ∨ j = 20
  | _ => True

theorem preserves {n i t r} (accept : Admitted i) (ok : convert n initial i = some (r,t)) : t = initial := by
  have same : ∀ x v u, Admitted x → Conversion.Exotic.run (methods n) Symbols.Constant.toPrimitive.id initial
      (some .number) x = some (v,u) → u = initial := by
    intro x v u allowed yes
    cases x with
    | primitive | symbol => cases yes;rfl
    | object j =>
      rw [Admitted] at allowed
      rcases allowed with h | h | h
      · subst j;rw [Conversion.Exotic.run_iff.mpr (ordered n).string] at yes;cases yes;rfl
      · subst j;rw [Conversion.Exotic.run_iff.mpr (ordered n).number] at yes;cases yes;rfl
      · subst j;rw [Conversion.Exotic.run_iff.mpr (ordered n).exotic] at yes;cases yes;rfl
  rw [convert,Strings.toNumber,Strings.coerce] at ok
  obtain ⟨⟨v,u⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
  have unchanged := same _ _ _ accept first
  subst u
  cases v with
  | typeError | throwValue => cases ok; rfl
  | normal val =>
    change (codec.asNumber val).map (fun x => (x,initial)) = some (r,t) at ok
    cases h : codec.asNumber val <;> rw [h] at ok <;> cases ok
    rfl

end JsProof.Test262.IntlSegmentIndex
