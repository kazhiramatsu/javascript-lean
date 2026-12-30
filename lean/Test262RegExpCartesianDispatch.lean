import Test262RegExpCartesianClosure

/-! Dispatch is restricted to the newly returned function. No
builtin matcher is available on the ordinary receiver. Subject and
replacement are read before @@replace. Match and group are read inside
exec, and the expected string is read later by the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpCartesian
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number)
open Iteration

def call (p : Program) (x : Site) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) :=
  if fn = .object x.method ∧ recv = .object x.receiver then
    match args with
    | [.primitive (.text _)] => execute p h
    | _ => none
  else none

def library (p : Program) (x : Site) : RegExpExec.Ops State where
  strings := { RegExpSteps.ops.strings with
    conversion := ⟨StringScripts.lookup,fun _ v => decide (v = .object x.method),call p x⟩ }
  getter := access x
  setter := StringScripts.getter
  fuel := 3
  branded _ _ := false
  builtin _ _ _ := none

def ops (p : Program) (x : Site) : Objects.RegExpMatches.Ops State where
  exec := library p x
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun s => s.length + 3

theorem dispatched (ok : RegExpExec.Executes (library p x) h x.receiver s (.normal result,t)) :
    ∃ u j, RegExpExec.Read (library p x) h x.receiver RegExpExec.execKey
      (.normal (.object x.method),u) ∧
      Executed p u (.normal (.object j),t) ∧ result = some j := by
  cases ok with
  | normal read dispatched =>
    rename_i v u
    cases dispatched with
    | user available done =>
      have eq : v = .object x.method := of_decide_eq_true available
      subst v
      cases done with
      | normal run accepted =>
        change call p x u (.object x.method) (.object x.receiver) [.primitive (.text s)] = _ at run
        rw [call,ite_eq_left ⟨rfl,rfl⟩] at run
        have e := executed run
        obtain ⟨j,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := executed run
        cases eq
        cases accepted
        exact ⟨u,j,read,e,rfl⟩
    | builtin _ yes => cases yes

def replacePath (p : Program) (x : Site) :=
  RegExpProtocol.Kind.replace.loan ++ [binding p.receiver (.object x.receiver)]

def action (p : Program) (i : ObjectId) : Body := fun n h => do
  let (x,u) ← make p h
  if resolve u (replacePath p x) then
    let s ← loadText u p.input.name
    let template ← loadText u p.replacement.name
    let (.normal (.primitive (.text r)),z) ←
      RegExpSubstitution.applyCall (ops p x) u (.object x.receiver) (text s) (text template) | none
    observe p i n r z
  else none

def Action (p : Program) (i : ObjectId) : Effect := fun n h t =>
  ∃ x u s template r z, Made p h x u ∧ Resolved u (replacePath p x) ∧
    (binding p.input.name (text s)).Read u ∧ (binding p.replacement.name (text template)).Read u ∧
    RegExpSubstitution.Applied (ops p x) u (.object x.receiver) (text s) (text template)
      (.normal (text r),z) ∧ Observed p i n r z t

theorem acted (ok : action p i n h = some t) : Action p i n h t := by
  obtain ⟨⟨x,u⟩,site,tail⟩ := Assign.bind_some_iff.mp ok
  dsimp only at tail
  split at tail
  next yes =>
    obtain ⟨s,subject,rest⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨tpl,template,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,call,done⟩ := Assign.bind_some_iff.mp last
    split at done
    next _ _ eq =>
      cases eq
      exact ⟨x,u,s,tpl,_,_,made site,resolved yes,loaded subject,loaded template,
        RegExpSubstitution.applied_iff.mp call,observed done⟩
    next => cases done
  next => cases tail

end JsProof.Test262.RegExpCartesian
