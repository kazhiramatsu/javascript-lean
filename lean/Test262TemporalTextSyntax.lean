import Test262TemporalHelpers
import Test262TemporalInvalid

/-!
Positive string conversions. Every assertion is part of the program.
Choose the ISO goal and the method from the call. Expected output
fields are consumed only by the assertion after evaluating the call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open Values (Text)
open TemporalConstruct (Literal)
open TemporalHelpers (Helper)
open TemporalInvalid (Site Fixture)

structure Example where
  arg : Text
  zone : Option Text
  description : Text
  deriving Repr, Lean.ToExpr

inductive Action where
  | fromString (family : Family)
  | selfCompare (family : Family)
  | both (family : Family)
  | member (family : Family) (op : TemporalInvalid.Op)
  | localEquals (ns : Int)
  deriving Repr, Lean.ToExpr

def Action.site : Action → Site
  | .fromString f => ⟨f,.fromString⟩
  | .selfCompare f | .both f => ⟨f,.compare⟩
  | .member f op => ⟨f,op⟩
  | .localEquals _ => ⟨.zonedDateTime,.equals⟩

def Action.input (a : Action) : Family :=
  match a.site.op with
  | .withPlainTime | .toPlainDateTime | .toZonedDateTime => .time
  | _ => a.site.family

def Action.bound : Action → Bool
  | .both _ | .member _ _ => true
  | _ => false

inductive Expect where
  | equality (value : Bool)
  | sign (value : Int)
  | epoch (ns : Int)
  | calendar (id : Text)
  | zone (id : Option Text)
  | helper (fn : Helper) (args : List Literal)
  deriving Repr, Lean.ToExpr

def Expect.usesHelper : Expect → Bool
  | .helper _ _ => true
  | _ => false

structure Program where
  binding : Option Fixture
  early : Bool
  triples : Bool
  examples : List Example
  action : Action
  first : Expect
  second : Option Expect
  deriving Repr, Lean.ToExpr

def applyMember (op : TemporalInvalid.Op) (base value : ISO.Reading) : Option ISO.Result :=
  match op with
  | .equals => some (.equality (base.same value))
  | .since => ISO.difference value base
  | .until => ISO.difference base value
  | .withPlainTime | .toPlainDateTime => ISO.joinTime false base value
  | .toZonedDateTime => ISO.joinTime true base value
  | _ => none

structure Answers where
  first : ISO.Result
  second : Option ISO.Result := none
  deriving Repr, Lean.ToExpr

def Action.perform (value : ISO.Reading) (base : Option ISO.Reading) :
    Action → Option Answers
  | .fromString _ => some ⟨.value value,none⟩
  | .selfCompare _ => do return ⟨← ISO.compareEqual value value,none⟩
  | .both _ =>
    match base with
    | none => none
    | some other =>
      match ISO.compareEqual value other,ISO.compareEqual other value with
      | some left,some right => some ⟨left,some right⟩
      | _,_ => none
  | .member _ op => do return ⟨← applyMember op (← base) value,none⟩
  | .localEquals _ => do return ⟨.equality ((← base).same value),none⟩

def Answers.valid (a : Answers) : Bool :=
  a.first.valid && (match a.second with | some r => r.valid | none => true)

def matchesAnswer (zone : Option Text) : Expect → ISO.Result → Bool
  | .equality b,.equality c => decide (b = c)
  | .sign n,.comparison m => decide (n = m)
  | .epoch n,.value ⟨.instant m,_⟩ | .epoch n,.value ⟨.zonedUTC m,_⟩ => decide (n = m)
  | .calendar id,.value ⟨.zonedUTC _,_⟩ => decide (id = ISO.isoId)
  | .zone id,.value ⟨.zonedUTC _,z⟩ => decide ((id <|> zone) = some z.id)
  | .helper fn xs,.value v => TemporalHelpers.check v.payload fn xs
  | _,_ => false

def observed (p : Program) (e : Example) (out : Answers) : Bool :=
  matchesAnswer e.zone p.first out.first &&
  match p.second,out.second with
  | some x,some r => matchesAnswer e.zone x r
  | none,none => true
  | _,_ => false

end JsProof.Test262.TemporalText
