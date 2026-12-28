import Test262RegExpTemplateRealm

/-! A primitive String calls the method selected through its prototype.
The protocol then resolves @@replace on the regular expression, and
the intrinsic replacement algorithm reads the actual match results. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTemplate
open Objects
open Values (Text)
open StringScripts (World)
open Objects.Strings.Protocol (Input getV)

structure Call where
  all : Bool
  subject : Text
  template : Text
  deriving Lean.ToExpr

def Call.request (a : Call) (x : Frame) : Input :=
  ⟨if a.all then .replaceAll else .replace,text a.subject,.object x.id,text a.template⟩

theorem arguments (a : Call) (x : Frame) :
    (a.request x).actuals = [text a.subject,text a.template] := by
  dsimp only [Call.request]
  cases a.all <;> rfl

def invoke (a : Call) (x : Frame) (h : World) : Option (Text × World) := do
  let u ← StringTrim.locate (site a.all) h (text a.subject)
  let (.normal (some (.primitive (.text result))),t) ←
    Strings.Protocol.run .es2025 (protocol x) (a.request x) u | none
  return (result,t)

structure Called (a : Call) (x : Frame) (h : World) (result : Text) (t : World) : Prop where
  string : ∃ u, StringMethodLoan.Resolved (site a.all) h (text a.subject) u ∧
    Strings.Protocol.Executed .es2025 (protocol x) (a.request x) u
      (.normal (some (text result)),t)
  regexp : ∃ before v, getV (protocol x) before (a.request x) =
      some (.normal (.object StringFlags.replace),v) ∧
    RegExpSubstitution.Applied (library x) v (.object x.id)
      (text a.subject) (text a.template) (.normal (text result),t)

theorem called {a : Call} {x : Frame} (ok : invoke a x h = some (s,t)) :
    Called a x h s t := by
  obtain ⟨u,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,sent,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next =>
    cases last
    have ran := Strings.Protocol.run_iff.mp sent
    obtain ⟨before,fn,v,read,_,_,hit⟩ := ran.returned
    refine ⟨⟨u,StringTrim.located found,ran⟩,before,v,?_⟩
    rw [arguments] at hit
    change dispatch x v fn (.object x.id) [text a.subject,text a.template] = _ at hit
    rw [dispatch] at hit
    split at hit
    next same => subst fn;exact ⟨read,RegExpSubstitution.applied_iff.mp hit⟩
    next => cases hit
  next => cases last

theorem gate (x : Frame) (a : Call) (all : a.all = true)
    (regexp : (protocol x).strings.isRegExp h (.object x.id) = some (.normal true,u))
    (read : (protocol x).strings.conversion.get u x.id Strings.Protocol.flags =
      some (.normal (.primitive (.text f)),v))
    (valid : Strings.toText (protocol x).strings v (.primitive (.text f)) = some (.normal f,v))
    (missing : f.contains 103 = false) :
    Strings.Protocol.run .es2025 (protocol x) (a.request x) h = some (.typeError,v) := by
  have required : (a.request x).method.global = true := by rw [Call.request,all];rfl
  rw [Strings.Protocol.flags_first (i := x.id) rfl rfl required regexp,read]
  change Strings.Protocol.render _ _ (.primitive (.text f)) _ = _
  rw [Strings.Protocol.render]
  change Strings.Protocol.bind _ _ = _
  rw [valid]
  change Strings.Protocol.inspect _ _ f _ = _
  rw [Strings.Protocol.inspect,missing]
  rfl

end JsProof.Test262.RegExpTemplate

