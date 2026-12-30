import Test262RegExpDuckFlags

/-! A forwarding exec first copies the cursor into the distinct real
RegExp. Both direct and delegated calls enter the same intrinsic.
The latter selects the method on this.regExp a second time. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuck
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpCursor (Method)
open RegExpMatchReject (put written)

def copyIn (x : Instance) (h : World) : Option World := do
  if (holder x).check h then
    let (v,t) ← StringMutation.read h x.id lastKey
    put t x.pair.j lastKey v
  else none

def CopiedIn (x : Instance) (h t : World) :=
  (holder x).Read h ∧ ∃ v,
    Get StringScripts.getter h x.id lastKey (.object x.id) 3 (.normal v,h) ∧
    Set StringScripts.getter h x.pair.j lastKey v (.object x.pair.j) 3 (.normal true,t)

theorem copied_in (ok : copyIn x h = some t) : CopiedIn x h t := by
  unfold copyIn at ok
  split at ok
  next held =>
    obtain ⟨⟨v,u⟩,read,put⟩ := Assign.bind_some_iff.mp ok
    have same := RegExpExecReuse.preserved read
    subst u
    exact ⟨Lookup.read held,v,StringMutation.read_iff.mp read,written put⟩
  next => cases ok

/-- On the plain path the actual matcher must see a numeric cursor.
The numeric check is a proof observation with no extra visible Get. -/
def numerical (x : Instance) (hook : Option Hook) (h : World) : Bool :=
  match hook with
  | some _ => true
  | none =>
    match StringMutation.read h x.pair.j lastKey with
    | some (.primitive (.number _),_) => true
    | _ => false

def Numerical (x : Instance) (hook : Option Hook) (h : World) :=
  hook = none → ∃ n,
    Get StringScripts.getter h x.pair.j lastKey (.object x.pair.j) 3
      (.normal (.primitive (.number n)),h)

theorem numeric_read (ok : numerical x hook h = true) : Numerical x hook h := by
  intro empty
  subst hook
  unfold numerical at ok
  dsimp only at ok
  split at ok
  next n t read =>
    have same := RegExpExecReuse.preserved read
    subst t
    exact ⟨n,StringMutation.read_iff.mp read⟩
  next => cases ok

def intrinsic (x : Instance) (hook : Option Hook) (s : Text) (h : World) :
    Option (Outcome State Objects.Value) := do
  if (x.duck = true → (holder x).check h = true) ∧ (Method.exec.lookup x.pair.j).check h = true ∧
      numerical x hook h = true then
    let ops := operations x.pair hook
    let (.normal arg,t) ← Strings.toText ops.strings h (.primitive (.text s)) | none
    let hit ← Objects.RegExpContext.run ops x.pair.second.rule t x.pair.j arg
    return hit.map RegExpUnit.external
  else none

def Intrinsic (x : Instance) (hook : Option Hook) (s : Text) (h : World)
    (out : Outcome State Objects.Value) :=
  let ops := operations x.pair hook
  (x.duck = true → (holder x).Read h) ∧ (Method.exec.lookup x.pair.j).Read h ∧
  Numerical x hook h ∧ ∃ arg t hit, Strings.Coerced ops.strings h (.primitive (.text s))
    .string ops.strings.codec.asText (.normal arg,t) ∧
    Objects.RegExpContext.Executed ops x.pair.second.rule t x.pair.j arg hit ∧
    hit.map RegExpUnit.external = out

theorem intrinsic_call (ok : intrinsic x hook s h = some out) : Intrinsic x hook s h out := by
  unfold intrinsic at ok
  split at ok
  next yes =>
    obtain ⟨⟨c,t⟩,str,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal arg =>
      obtain ⟨hit,ran,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨fun d => Lookup.read (yes.1 d),Lookup.read yes.2.1,numeric_read yes.2.2,
        arg,t,hit,Strings.coerce_iff.mp str,Objects.RegExpContext.run_iff.mp ran,rfl⟩
    | _ => cases rest
  next => cases ok

end JsProof.Test262.RegExpDuck
