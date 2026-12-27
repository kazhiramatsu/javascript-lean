import ObjectArrayJoinValid
import Test262ConcatSplit
import Test262NumericText

/-! The Array prototype already owns its toString method. Install join
and retain its identity for borrowed calls. Only operations on array
indices and lengths can affect the primitive wrappers in this realm. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.JoinScripts
open Objects Values

abbrev V := Objects.Value
abbrev State := SearchEffects.State
abbrev Realm := SearchEffects.Realm
abbrev Printer := Number → Option Text
abbrev Render := Realm → V → Option (Outcome State Text)

inductive Method where
  | join | stringify
  deriving DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .join => "join"
  | .stringify => "toString"

def Method.key : Method → Key
  | .join => ArrayJoin.joinKey
  | .stringify => Conversion.toStringKey

def Method.slot : Method → ObjectId
  | .join => SearchEffects.initial.nodes.length
  | .stringify => ArrayScripts.initial.nodes.length - 1

def Method.arity : Method → Nat
  | .join => 1
  | .stringify => 0

def initial : Realm :=
  let (i,t) := SearchEffects.initial.allocate (CallbackScripts.routine 1)
  let a := (t.node ArrayScripts.arrayProto).getD {}
  t.setNode ArrayScripts.arrayProto (a.put ArrayJoin.joinKey (.data (.object i) true false true))

theorem intrinsic (m : Method) : Constructors.Binds (Properties.standard "Array")
    ["Array","prototype",m.name] ⟨["Array","prototype"],m.name,m.name,m.arity⟩ := by
  cases m <;> rfl

theorem installed (m : Method) :
    search initial ArrayScripts.arrayProto m.key 1 =
      some (some ⟨ArrayScripts.arrayProto,.data (.object m.slot) true false true⟩) ∧
      initial.node m.slot = some (CallbackScripts.routine m.arity) := by
  cases m <;> exact ⟨rfl,rfl⟩

def wrapper (h : Realm) (i : ObjectId) : Option Datum :=
  (h.extra.base.wrappers.find? (fun p => p.1 == i)).map Prod.snd

def tag (h : Realm) (receiver : V) : V :=
  CallbackScripts.stringValue ("[object " ++ CallbackScripts.tag h receiver ++ "]")

def ordinary (h : Realm) (i : ObjectId) : Bool :=
  SearchEffects.ordinary h i || i == ArrayScripts.objectProto

def numericPrimitive (h : Realm) : V → Option (Outcome State ArraySearch.Offset)
  | .primitive (.text s) => do return (.normal (ArraySearch.truncate (← NumericText.toNumber s)),h)
  | v => SearchEffects.primitiveOffset h v

-- Coercing an Array-valued length can recursively invoke join. This
-- reader declines such a length rather than assuming a pure conversion.
def numeric (h : Realm) : V → Option (Outcome State ArraySearch.Offset)
  | .object i =>
    if ordinary h i then
      (Conversion.ordinary SearchEffects.conversion h i .number).bind fun out =>
        Outcome.bind out fun v t => numericPrimitive t v
    else do numericPrimitive h (.primitive (← wrapper h i))
  | v => numericPrimitive h v

def base : ArraySearch.Ops State :=
  {SearchEffects.ops with
    convert := numeric
    box h v := match v with
      | .symbol _ => none
      | _ => SearchEffects.ops.box h v}

def pureText (print : Printer) (h : Realm) : V → Option (Outcome State Text)
  | .object _ => none
  | .symbol _ => some (.typeError,h)
  | .primitive (.number n) => do return (.normal (← print n),h)
  | v => do return (.normal (← CallbackScripts.stringPart v),h)

def renderObject (print : Printer) (h : Realm) (i : ObjectId) : Option (Outcome State Text) :=
  if ordinary h i then
    (Conversion.ordinary SearchEffects.conversion h i .string).bind fun out =>
      Outcome.bind out fun v t => pureText print t v
  else if i == SearchScripts.Intrinsic.math.id || i == SearchScripts.Intrinsic.json.id then
    pureText print h (tag h (.object i))
  else do pureText print h (.primitive (← wrapper h i))

def checked (convert : Render) (h : Realm) (v : V) : Option (Outcome State Text) :=
  (convert h v).bind fun out =>
    Outcome.bind out fun s t =>
      if (Datum.text s).wellFormed then some (.normal s,t) else none

def ops (convert : Render) : ArrayJoin.Ops State :=
  ⟨base,checked convert⟩

theorem valid (convert : Render) : ArrayJoin.ValidText (ops convert) := by
  intro h v s t ok
  obtain ⟨⟨reply,u⟩,_,rest⟩ := Assign.bind_some_iff.mp ok
  cases reply with
  | typeError | throwValue => cases rest
  | normal units =>
    dsimp only [Outcome.bind] at rest
    split at rest
    · next good =>
      cases rest
      exact ((Datum.wellFormed_iff (.text s)).mp good).1
    · cases rest

abbrev budget := RangeScripts.budget

def join (convert : Render) (h : Realm) (receiver separator : V) : Option (Outcome State V) :=
  (ArrayJoin.invoke (ops convert) h receiver separator budget).map
    (Outcome.map fun s => Objects.Value.primitive (.text s))

def callable (h : Realm) : V → Bool
  | .object i => CallbackScripts.functionObject h i
  | _ => false

def call (convert : Render) (h : Realm) (method receiver : V) (args : List V) :
    Option (Outcome State V) := do
  guard args.isEmpty
  let .object i := method | none
  if i = Method.join.slot then return ← join convert h receiver .undef
  if i = ArrayScripts.objectString then return (.normal (tag h receiver),h)
  SearchEffects.user h i receiver

def dispatch (convert : Render) : ArrayJoin.Dispatch State :=
  ⟨base,callable,call convert,.object ArrayScripts.objectString⟩

-- A finite nesting limit is a refusal boundary. It never simulates an
-- empty result for a cyclic array. An array's inherited toString and
-- valueOf are pristine in this grammar. Its join property may change.
def render (print : Printer) : Nat → Render
  | depth,h,.object i =>
    if ArrayScripts.isArray (SearchEffects.project h) i then
      match depth with
      | 0 => none
      | n+1 =>
        (ArrayJoin.stringify (dispatch (render print n)) h (.object i)).bind fun out =>
          Outcome.bind out fun v t =>
            match v with
            | .object _ => some (.typeError,t)
            | _ => pureText print t v
    else renderObject print h i
  | _,h,v => pureText print h v

def convert (print : Printer) := render print 8

def invoke (print : Printer) (h : Realm) (receiver : V) (args : List V) :
    Method → Option (Outcome State V)
  | .join => join (convert print) h receiver (args.head?.getD .undef)
  | .stringify => ArrayJoin.stringify (dispatch (convert print)) h receiver

end JsProof.Test262.JoinScripts
