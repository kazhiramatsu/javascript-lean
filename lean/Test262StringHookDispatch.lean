import Test262StringHookProperty

/-! GetMethod can throw while reading the property, or invoke the
returned method with the original pattern and the method-specific
argument list. No argument conversion precedes either abrupt path. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringHook
open Objects
open StringScripts (State World getter)
open Strings.Protocol (Executed Fetched)

def lookupResult (h : World) : Body → Outcome State Objects.Value
  | .getter => StringScripts.raiseError h
  | _ => (.normal closure,h)

def outcome (p : Program) (h : World) : Strings.Protocol.Result State :=
  match p.body with
  | .record _ => (.normal (some sentinel),save h target p.input.actuals)
  | _ => error h

theorem lookup (own : Own p h) :
    Get getter h 23 (property p.method) target 3 (lookupResult h p.body) := by
  obtain ⟨o,hit,desc⟩ := own
  refine ⟨some ⟨23,p.body.descriptor⟩,.own hit desc,?_⟩
  cases p.body with
  | getter => exact Read.getter (g:=25) (s:=none) (e:=false) (c:=false)
  | _ => exact Read.data

theorem fetched {p : Program} {h : World} (read :
    Get getter h 23 (property p.method) target 3 (lookupResult h p.body)) :
    Fetched (ops p.body) p.input h (outcome p h) := by
  have step : Strings.Protocol.getV (ops p.body) h p.input = some (lookupResult h p.body) :=
    get_iff.mp read
  cases p with
  | mk m s d b =>
    cases b with
    | getter => exact .raised step
    | throwing =>
      exact .normal (a:=closure) (t:=h) step
        (.called (out:=StringScripts.raiseError h) rfl rfl rfl)
    | record x =>
      let vs := (Program.mk m s d (.record x)).input.actuals
      exact .normal (a:=closure) (t:=h) step
        (.called (out:=(.normal sentinel,save h target vs)) rfl rfl rfl)

theorem plain (b : Body) (absent : Search h 23 StringScripts.matchKey 3 none) :
    (ops b).strings.isRegExp h target = some (.normal false,h) := by
  have read : Get getter h 23 StringScripts.matchKey target 3 (.normal .undef,h) :=
    ⟨none,absent,.absent⟩
  change StringScripts.isRegExp (fun _ _ => false) h (.object 23) = _
  rw [StringScripts.isRegExp,StringScripts.lookup_iff.mpr read]
  rfl

theorem dispatched (ready : Ready p h) (edition : Strings.Protocol.Edition) :
    Executed edition (ops p.body) p.input h (outcome p h) := by
  have call := fetched (lookup ready.2.1)
  have yes : Strings.Protocol.eligible edition p.input.pattern = true := by
    cases edition <;> rfl
  rw [Strings.Protocol.Executed,yes]
  change (if p.method.global then Strings.Protocol.Then
      ((ops p.body).strings.isRegExp h target)
      (Strings.Protocol.Guarded (ops p.body) p.input 23) (outcome p h)
    else Fetched (ops p.body) p.input h (outcome p h))
  split
  next global => exact .normal (a:=false) (t:=h) (plain _ (ready.2.2.2 global)) call
  next => exact call

end JsProof.Test262.StringHook
