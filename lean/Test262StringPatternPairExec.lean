import Test262StringPatternPairMatch

/-! Independently resolve and call RegExp with a non-object operand.
Primitive sources cannot trigger the IsRegExp identity shortcut.
Read the prototype first. Pure conversion and compilation supply
fresh matcher slots. Complete the ordinary exec lookup and branded execution in the same heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternPair
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringPattern (Compiled Created)
open RegExpMatch (Lookup)
open PrimitiveHome (key)
open RegExpProtocol (Instance)

def resolve (h : World) (atSite : Lookup) : Bool := atSite.check h

def binding : Lookup := ⟨RegExpIterator.globalId,key "RegExp",.object StringMatchIterator.ctor⟩
def prototype : Lookup :=
  ⟨StringMatchIterator.ctor,key "prototype",.object StringFlags.prototype⟩

def build (h : World) (d : Datum) : Option (Instance × World) := do
  guard (resolve h prototype)
  let (.normal s,t) ← StringPattern.source h d | none
  let pat ← StringPattern.compile s
  return StringPattern.create pat t

def Built (h : World) (d : Datum) (r : Instance) (u : World) : Prop :=
  prototype.Read h ∧ ∃ s t pat, StringPattern.Source h d s t ∧
    Compiled s pat ∧ Created pat t r u

theorem built (ok : build h d = some (r,u)) : Built h d r u := by
  obtain ⟨_,proto,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,source,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | normal s =>
    obtain ⟨pat,code,done⟩ := Assign.bind_some_iff.mp rest
    have eq : StringPattern.create pat t = (r,u) := Option.some.inj done
    have made := StringPattern.created pat t
    rw [eq] at made
    exact ⟨RegExpMatch.Lookup.read (GeneratorMeta.guarded proto),s,t,pat,
      StringPattern.sourced source,StringPattern.compiled code,made⟩
  | _ => cases rest

def executed (h : World) (arg : Argument) (subject : Text) : Option (ObjectId × World) := do
  guard (resolve h binding)
  let (d,b) := evaluate h arg
  let (r,u) ← build b d
  let (.normal (.object result),t) ←
    RegExpCursor.invoke r.context .exec u (RegExpCursor.argument subject) | none
  return (result,t)

def Executed (h : World) (arg : Argument) (subject : Text) (result : ObjectId) (t : World) :=
  binding.Read h ∧ ∃ d b r u, Evaluated h arg d b ∧ Built b d r u ∧
    RegExpCursor.Invoked r.context .exec u (RegExpCursor.argument subject)
      (.normal (.object result),t)

theorem executed_ok (ok : executed h arg subject = some (result,t)) :
    Executed h arg subject result t := by
  obtain ⟨_,lookup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,u⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,w⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | normal x =>
    cases x <;> cases done
    exact ⟨RegExpMatch.Lookup.read (GeneratorMeta.guarded lookup),_,_,_,_,
      evaluated h arg,built made,RegExpCursor.invoked ran⟩
  | _ => cases done

end JsProof.Test262.StringPatternPair
