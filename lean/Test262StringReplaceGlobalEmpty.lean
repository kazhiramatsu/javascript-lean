import Test262StringReplacePlain
import Test262StringPatternTemplateRun

/-! An undefined pattern selects the empty source. The explicit
single g flag is converted separately. Allocate before conversion,
then initialize lastIndex through ordinary Set. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpProtocol (Instance)
open StringPatternBuild (shell zero)
open StringPatternReplace (text)

def global : RegExpSyntax.Literal := ⟨⟨.empty,0,true,false,false⟩,[103]⟩

theorem parsed_empty :
    RegExpSyntax.expression false 0 .empty 0 [] = some (global.code.pattern,0,[]) ∧
    RegExpSyntax.flags ['g'] = true ∧ global.code.global = true ∧
    global.code.sticky = false ∧ global.code.fold = false ∧
    global.code.captures = global.code.pattern.slots.length := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def build (name : String) : Option (Instance × World) := do
  let h ← StringReplacePlain.setup (.hoisted name)
  guard (RegExpMatch.resolve h StringPatternObject.ctor)
  guard ((StringReplacePlain.binding name .undef).check h)
  let (i,t) := h.allocate shell
  let (.normal [],u) ← StringPattern.source t .undef | none
  let (.normal [103],w) ← Strings.toText operations u (text [103]) | none
  let done ← RegExpMatchReject.put w i RegExpExec.lastKey zero
  return (StringPatternBuild.attach i global,done)

def Built (name : String) (r : Instance) (done : World) :=
  ∃ (h : World) (i : ObjectId) (t u w : World), StringReplacePlain.Started (.hoisted name) h ∧
    RegExpMatch.Resolved h StringPatternObject.ctor ∧
    (StringReplacePlain.binding name .undef).Read h ∧
    h.node i = none ∧ t.node i = some shell ∧
    StringPattern.Source t .undef [] u ∧ StringPattern.Converted u (text [103]) [103] w ∧
    Objects.Set StringScripts.getter w i RegExpExec.lastKey zero (.object i) 3 (.normal true,done) ∧
    r = StringPatternBuild.attach i global

theorem built (ok : build name = some (r,t)) : Built name r t := by
  obtain ⟨h,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,u⟩,source,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    obtain ⟨⟨d,w⟩,cast,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      obtain ⟨_,updated,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨h,_,_,_,_,StringReplacePlain.started start,
        RegExpMatch.resolved (GeneratorMeta.guarded ctor),
        RegExpMatch.Lookup.read (GeneratorMeta.guarded read),
        h.allocate_fresh shell,h.node_allocate shell,StringPattern.sourced source,
        Strings.coerce_iff.mp cast,RegExpMatchReject.written updated,rfl⟩
    next => cases rest
  next => cases rest

end JsProof.Test262.StringReplaceGlobal
