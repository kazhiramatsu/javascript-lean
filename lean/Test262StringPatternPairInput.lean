import Test262StringPatternFields

/-! Construct the subject once. A normal empty function body yields
undefined. An own undefined toString causes OrdinaryToPrimitive to
skip it and try valueOf. There are no symbol hooks in this fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternPair
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringScripts (Argument Body evaluate operations)
open StringPattern (Subject Made initial)

inductive Method where
  | toString | valueOf
  deriving Lean.ToExpr

def emptyBody : Body := ⟨none,.give (.atom (.datum .undef))⟩

theorem empty_body (h : World) :
    StringScripts.invoke emptyBody h = some (.normal .undef,h) := rfl

def Method.object : Method → Argument
  | .toString => .object [(Conversion.toStringKey,.method emptyBody)]
  | .valueOf => .object [(Conversion.valueOfKey,.method emptyBody),
      (Conversion.toStringKey,.datum .undef)]

inductive Input where
  | text (s : Text) (mode : Subject)
  | object (method : Method) (boxed : Bool)
  deriving Lean.ToExpr

def finish (h : World) (s : Text) (boxed : Bool) : Option (Objects.Value × World) :=
  if boxed then do
    guard (RegExpMatch.resolve h StringPattern.constructor)
    StringScripts.simple (.boxed (.datum (.text s))) h
  else some (.primitive (.text s),h)

def receive : Input → Option (Objects.Value × World)
  | .text s mode => do
    guard (StringPattern.charRange s && s.length ≤ 192)
    StringPattern.make s mode
  | .object m boxed => do
    let (v,h) ← evaluate m.object initial
    guard (RegExpMatch.resolve h [StringPattern.stringBinding])
    let (.normal s,t) ← Strings.toText operations h v | none
    finish t s boxed

inductive Finished (h : World) (s : Text) : Bool → Objects.Value → World → Prop where
  | primitive : Finished h s false (.primitive (.text s)) h
  | wrapped : RegExpMatch.Resolved h StringPattern.constructor →
      StringScripts.simple (.boxed (.datum (.text s))) h = some (v,t) → Finished h s true v t

inductive Received : Input → Objects.Value → World → Prop where
  | literal : Made s mode v t → Received (.text s mode) v t
  | conversion {m : Method} : evaluate m.object initial = some (x,h) →
      RegExpMatch.Resolved h [StringPattern.stringBinding] →
      StringPattern.Converted h x s u → Finished u s b v t →
      Received (.object m b) v t

theorem finished (ok : finish h s b = some (v,t)) : Finished h s b v t := by
  cases b with
  | false => cases ok; exact .primitive
  | true =>
    obtain ⟨_,ready,wrap⟩ := Assign.bind_some_iff.mp ok
    exact .wrapped (RegExpMatch.resolved (GeneratorMeta.guarded ready)) wrap

theorem received (ok : receive a = some (v,t)) : Received a v t := by
  cases a with
  | text =>
    obtain ⟨_,_,made⟩ := Assign.bind_some_iff.mp ok
    exact .literal (StringPattern.made made)
  | object =>
    obtain ⟨⟨x,h⟩,obj,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,binding,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨c,u⟩,cast,final⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal =>
      exact .conversion obj (RegExpMatch.resolved (GeneratorMeta.guarded binding))
        (Strings.coerce_iff.mp cast) (finished final)
    | _ => cases final

end JsProof.Test262.StringPatternPair
