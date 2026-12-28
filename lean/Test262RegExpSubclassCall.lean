import Test262RegExpSubclassSpread
import Test262RegExpTemplateCall

/-! The inherited RegExp replacement algorithm receives the original
derived instance. It collects matches through RegExpExec before
performing any replacement. Only a normal super completion reaches
the update of the lexical call counter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpTemplate (text site)
open StringMatchIterator (builtinExec)
open Objects.Strings.Protocol (Input getV)

structure Methods where
  thrown : Text
  strings : Strings.Ops State := StringCalls.ops

def native (m : Methods) (x : Frame) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with getter := StringFlags.getter x.scope, strings := m.strings}

def library (m : Methods) (x : Frame) : Objects.RegExpMatches.Ops State where
  exec := RegExpDynamic.dispatch RegExpGlobalNamed.run (native m x) x.slots builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun s => s.length + 2

theorem intrinsic {x : Frame}
    (found : RegExpExec.Read (library m x).exec h x.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.Executes (library m x).exec h x.id s out ↔
      RegExpGlobalNamed.Executed (native m x) x.pattern t x.id s out :=
  RegExpGlobalNamed.dynamic found (original x).1

def tick (h : World) := {h with extra.ticks := "replace" :: h.extra.ticks}
def reset (h : World) := {h with extra.ticks := []}

def delegate (m : Methods) (x : Frame) (h : World) (a b : Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let t ← callee h x.id [a,b]
  Outcome.after (RegExpSubstitution.applyCall (library m x) t (.object x.id) a b)
    fun v u => some (.normal v,tick u)

theorem failed (ready : callee h x.id [a,b] = some t)
    (bad : RegExpSubstitution.Applied (library m x) t (.object x.id) a b (.throwValue e,u)) :
    delegate m x h a b = some (.throwValue e,u) := by
  rw [delegate,ready]
  change Outcome.after _ _ = _
  rw [RegExpSubstitution.applied_iff.mpr bad]
  rfl

theorem forwarded_call (ok : delegate m x h a b = some (.normal result,t)) :
    ∃ u v, Callee h x.id [a,b] u ∧
      RegExpSubstitution.Applied (library m x) u (.object x.id) a b (.normal result,v) ∧ t = tick v := by
  obtain ⟨u,got,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨first,v⟩,call,done⟩ := Assign.bind_some_iff.mp last
  cases first with
  | throwValue | typeError => cases done
  | normal value =>
    cases done
    exact ⟨u,v,resolved_super got,RegExpSubstitution.applied_iff.mp call,rfl⟩

def dispatch (m : Methods) (x : Frame) (h : World) (f receiver : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) :=
  if f = .object poison then some (.throwValue (text m.thrown),h)
  else if f = .object overrideId ∧ receiver = .object x.id then
    match args with
    | [a,b] => delegate m x h a b
    | _ => none
  else none

def protocol (m : Methods) (x : Frame) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with
    strings.conversion.call := dispatch m x
    strings.conversion.callable := fun h v => decide (v = .object overrideId ∨ v = .object poison) ||
      StringFlags.callable h v}

theorem throwing (m : Methods) (x : Frame) (h : World) (r : Objects.Value) :
    (protocol m x).strings.conversion.call h (.object poison) r [] =
      some (.throwValue (text m.thrown),h) := by
  change dispatch m x h (.object poison) r [] = _
  rfl

def request (x : Frame) (a b : Objects.Value) : Input := ⟨.replaceAll,a,.object x.id,b⟩

def invoke (m : Methods) (x : Frame) (a b : Objects.Value) (h : World) :
    Option (Text × World) := do
  let u ← StringTrim.locate (site true) h a
  let (.normal (some (.primitive (.text result))),t) ←
    Strings.Protocol.run .es2025 (protocol m x) (request x a b) u | none
  return (result,t)

structure Called (m : Methods) (x : Frame) (a b : Objects.Value)
    (h : World) (s : Text) (t : World) : Prop where
  string : ∃ u, StringMethodLoan.Resolved (site true) h a u ∧
    Strings.Protocol.Executed .es2025 (protocol m x) (request x a b) u
      (.normal (some (text s)),t)
  superCall : ∃ before v u w, getV (protocol m x) before (request x a b) =
      some (.normal (.object overrideId),v) ∧ Callee v x.id [a,b] u ∧
    RegExpSubstitution.Applied (library m x) u (.object x.id) a b (.normal (text s),w) ∧
    t = tick w

theorem called {x : Frame} (ok : invoke m x a b h = some (s,t)) :
    Called m x a b h s t := by
  obtain ⟨u,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,sent,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next =>
    cases last
    have ran := Strings.Protocol.run_iff.mp sent
    obtain ⟨before,f,v,read,_,_,hit⟩ := ran.returned
    refine ⟨⟨u,StringTrim.located found,ran⟩,before,v,?_⟩
    change dispatch m x v f (.object x.id) [a,b] = _ at hit
    rw [dispatch] at hit
    split at hit
    next => cases hit
    next =>
      split at hit
      next same =>
        rw [same.1] at read
        obtain ⟨_,_,ready,done,count⟩ := forwarded_call hit
        exact ⟨_,_,read,ready,done,count⟩
      next => cases hit
  next => cases last

end JsProof.Test262.RegExpSubclass
