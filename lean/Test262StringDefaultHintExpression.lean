import Test262StringDefaultHintState
import ObjectCompoundBinary

/-! A default hint for equality and addition versus a string hint for
property access. On the right of in the literal is evaluated before
the left operand's ToPropertyKey. The property cases require an
actual own hit, so no omitted inherited descriptor can be observed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

def prim := Symbols.Constant.toPrimitive.id

def textResult : Outcome State Objects.Value → Option (Text × World)
  | (.normal (.primitive (.text s)),t) => some (s,t)
  | _ => none

def coerce (h : World) (hint : Option Conversion.Hint) (i : ObjectId) :=
  (Conversion.Exotic.run StringScripts.conversion prim h hint (.object i)).bind textResult

abbrev Coerced (h : World) (hint : Option Conversion.Hint) (i : ObjectId) (s : Text)
    (t : World) := Conversion.Exotic.Converts StringScripts.conversion prim h hint
      (.object i) (.normal (.primitive (.text s)),t)

theorem coerced (ok : coerce h hint i = some (s,t)) : Coerced h hint i s t := by
  obtain ⟨⟨c,u⟩,yes,done⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | text a => cases done; exact Conversion.Exotic.run_iff.mp yes
      | _ => cases done
    | _ => cases done
  | _ => cases done

def combine : Compound.Binary → Objects.Value → Objects.Value →
    Option (Objects.Completion Objects.Value)
  | .add,.primitive (.text a),.primitive (.text b) => do
    guard (Strings.allowed (a ++ b))
    return .normal (.primitive (.text (a ++ b)))
  | _,_,_ => none

def arithmetic : Compound.Arithmetic State :=
  ⟨StringScripts.conversion,prim,fun _ => none,combine⟩

def Right.resolve (h : World) : Right → Option Objects.Value
  | .text s => some (.primitive (.text s))
  | .name x => (box h x).map Objects.Value.object

def objectId : Objects.Value → Option ObjectId
  | .object i => some i
  | _ => none

def recordId (h : World) (x : String) : Option ObjectId :=
  (lookup h x).bind objectId

def normal : Outcome State Objects.Value → Option (Objects.Value × World)
  | (.normal v,t) => some (v,t)
  | _ => none

def owned (h : World) (i : ObjectId) (s : Text) := do
  let o ← h.node i
  o.own (.string s)

def readOwn (h : World) (i : ObjectId) (s : Text) : Option (Objects.Value × World) := do
  let _ ← owned h i s
  (StringScripts.lookup h i (.string s)).bind normal

def hasOwn (h : World) (i : ObjectId) (s : Text) : Option (Objects.Value × World) := do
  let _ ← owned h i s
  let some _ ← search h i (.string s) 3 | none
  return (.primitive (.flag true),h)

def evaluate (h : World) : Query → Option (Objects.Value × World)
  | .loose x s => do
    let i ← box h x
    let (a,t) ← coerce h none i
    return (.primitive (.flag (decide (a = s))),t)
  | .add x y => do
    let i ← box h x
    let right ← y.resolve h
    (Compound.calculate arithmetic .add h (.object i) right).bind normal
  | .field obj x => do
    let i ← recordId h obj
    let j ← box h x
    let (s,t) ← coerce h (some .string) j
    readOwn t i s
  | .member x fs => do
    let j ← box h x
    let (o,t) ← StringScripts.evaluate (literal fs) h
    let i ← objectId o
    let (s,u) ← coerce t (some .string) j
    hasOwn u i s

end JsProof.Test262.StringDefaultHint
