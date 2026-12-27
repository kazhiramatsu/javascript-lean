import Test262DynamicArgumentStore

/-!
Use the string hint and resolve @@toPrimitive before toString. A dedicated heap projection distinguishes own methods, prototype patches and the default array path through join. The latter accepts only zero or one string element. An unmodelled built-in is never guessed to be a path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values
open Objects (Heap Object Descriptor Outcome)
open Objects.Conversion (Operations toStringKey)
open Objects.Conversion.Exotic (Converts)

inductive Operand where
  | text (v : Text)
  | array (item : Option Text)
  | object (kind : Prototype) (method : Option Ref)
  deriving Repr

def replacement (kind : Prototype) : List Override → Option Ref
  | [] => none
  | x :: xs => if x.owner = kind then some x.body else replacement kind xs

def inherited (s : State) : Operand → Option Ref
  | .object kind _ => replacement kind s.installed
  | .array _ => replacement .array s.installed
  | .text _ => none

def ownMethod : Operand → Option Ref
  | .object _ method => method
  | _ => none

def arrayData (value : Option Text) : List (Objects.Key × Descriptor) :=
  let index := match value with
    | none => []
    | some v => [(key "0",data (.text v))]
  let len := if value.isSome then 1 else 0
  index ++ [(key "length",.data (.primitive (.number (Number.ofNat len))) true false false)]

def receiver (raw : Operand) : Object :=
  let o : Object := {prototype := some 1}
  match raw with
  | .array xs => {o with properties := arrayData xs}
  | .object _ (some _) => o.put toStringKey (.fresh (.object 2))
  | _ => o

def prototypeOf (s : State) (raw : Operand) : Object :=
  let fn := if (inherited s raw).isSome then 3 else 4
  let o : Object := {properties := [(toStringKey,.data (.object fn) true false true)]}
  match raw with
  | .array _ => o.put (key "join") (.data (.object 5) true false true)
  | _ => o

def projection (s : State) (raw : Operand) : Heap Unit :=
  ⟨[receiver raw,prototypeOf s raw,{},{},{},{}],()⟩

def primitive : Operand → Objects.Value
  | .text text => .primitive (.text text)
  | _ => .object 0

def read (h : Heap Unit) (id : Nat) (k : Objects.Key) :=
  Objects.get noGetter h id k (.object id) 2

def singletonJoin (h : Heap Unit) : Option Text := do
  let (.normal (.object 5),_) ← read h 0 (key "join") | none
  let (.normal (.primitive (.number n)),_) ← read h 0 (key "length") | none
  if n = Number.ofNat 0 then return []
  guard (n = Number.ofNat 1)
  let (.normal (.primitive (.text value)),_) ← read h 0 (key "0") | none
  return value

def call (s : State) (raw : Operand) (h : Heap Unit) (method this : Objects.Value)
    (args : List Objects.Value) : Option (Outcome Unit Objects.Value) := do
  guard (this = .object 0 ∧ args = [])
  let text ← match method with
    | .object 2 => (ownMethod raw).bind s.deref
    | .object 3 => (inherited s raw).bind s.deref
    | .object 4 => singletonJoin h
    | _ => none
  return (.normal (.primitive (.text text)),h)

def ops (s : State) (raw : Operand) : Operations Unit :=
  ⟨read,(fun _ method => match method with
      | .object 2 | .object 3 | .object 4 => true
      | _ => false),call s raw⟩

def toSpecifier (s : State) (raw : Operand) : Option Text := do
  let (.normal (.primitive (.text text)),_) ←
    Objects.Conversion.Exotic.run (ops s raw) 0 (projection s raw) (some .string) (primitive raw) | none
  return text

theorem converted {s raw text} (ok : toSpecifier s raw = some text) :
    ∃ h, Converts (ops s raw) 0 (projection s raw) (some .string) (primitive raw)
      (.normal (.primitive (.text text)),h) := by
  unfold toSpecifier at ok
  obtain ⟨⟨c,h⟩,step,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases ok
  | normal v =>
    cases v with
    | object | symbol => cases ok
    | primitive v =>
      cases v with
      | text t => cases ok; exact ⟨h,Objects.Conversion.Exotic.run_iff.mp step⟩
      | _ => cases ok

theorem text_specifier (s : State) (text : Text) : toSpecifier s (.text text) = some text := rfl

theorem own_wins (s : State) (text : Text) (kind : Prototype) :
    toSpecifier s (.object kind (some (.literal text))) = some text := rfl

theorem joined (text : Text) :
    singletonJoin (projection {} (.array (some text))) = some text := by
  have one : read (projection {} (.array (some text))) 0 (key "length") =
      some (.normal (.primitive (.number (Number.ofNat 1))),projection {} (.array (some text))) := rfl
  have method : read (projection {} (.array (some text))) 0 (key "join") =
      some (.normal (.object 5),projection {} (.array (some text))) := rfl
  have nz : Number.ofNat 1 ≠ Number.ofNat 0 := by decide
  unfold singletonJoin
  rw [method,one]
  simp only [Bind.bind,Option.bind,ite_eq_right nz]
  rfl

theorem default_array (text : Text) :
    toSpecifier {} (.array (some text)) = some text := by
  let raw := Operand.array (some text)
  let h := projection {} raw
  have step : call {} raw h (.object 4) (.object 0) [] =
      some (.normal (.primitive (.text text)),h) := by
    change (singletonJoin h >>= fun x => some (Objects.Completion.normal (Objects.Value.primitive (.text x)),h)) = _
    rw [show singletonJoin h = some text from joined text]
    rfl
  have rel : Objects.Conversion.Exotic.FromObject (ops {} raw) 0 h 0 (some .string)
      (.normal (.primitive (.text text)),h) := by
    apply Objects.Conversion.Exotic.FromObject.fallback (method := .primitive .undef) (t := h) rfl rfl
    apply Objects.Conversion.Ordinary.immediate
    exact Objects.Conversion.Attempts.called (v := .object 4) (t := h)
      (out := (.normal (.primitive (.text text)),h)) rfl rfl step
  unfold toSpecifier
  rw [show Objects.Conversion.Exotic.run (ops {} raw) 0 h (some .string) (primitive raw) =
    some (.normal (.primitive (.text text)),h) from Objects.Conversion.Exotic.run_iff.mpr rel]
  rfl

end JsProof.Test262.DynamicArgument
