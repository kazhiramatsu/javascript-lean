import Test262StringSplitObject

/-! Resolve the method and the ES2025 protocol gate before the
fallback. The same ordinary heap flows through setup, property reads,
conversions, and observations of a success or an abrupt result. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplitOrder
open Objects
open StringScripts (State World)
open Values (Text)
open StringSplit (splitKey splitFn borrow initial)

inductive Expected where
  | fields (xs : List Text)
  | caught (s : Text)
  | error
  deriving Repr, Lean.ToExpr

structure Program where
  separator : Source
  limit : Source
  receiver : StringCalls.Input
  target : StringSplit.Target
  expected : Expected
  deriving Repr, Lean.ToExpr

abbrev Log := Strings.Trace State
abbrev Result := Objects.Completion (List Text)

def apply (ms : Methods) (h : World) (r sep lim : Objects.Value) :
    Option (Log × Result) := do
  let (.normal f,t) ← StringSplit.lookup h r splitKey | none
  if f = splitFn then
    let (.normal none,u) ← Strings.Protocol.run .es2025 (protocol ms) ⟨.split,r,sep,lim⟩ t | none
    Strings.SplitOrder.run uint (ops ms) u r sep lim
  else none

def Applied (ms : Methods) (h : World) (r sep lim : Objects.Value) (log : Log) (result : Result) :=
  ∃ t u, StringEdition.Listed .split ∧ StringSplit.Lookup h splitKey splitFn r t ∧
    Strings.Protocol.Executed .es2025 (protocol ms) ⟨.split,r,sep,lim⟩ t (.normal none,u) ∧
    Strings.SplitOrder.Executed uint (ops ms) u r sep lim log result

theorem applied (ok : apply ms h r sep lim = some (log,result)) :
    Applied ms h r sep lim log result := by
  obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f t =>
    split at rest
    next yes =>
      subst f
      obtain ⟨answer,gate,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next u =>
        exact ⟨t,u,StringEdition.listed _,StringSplit.looked read,Strings.Protocol.run_iff.mp gate,
          Strings.SplitOrder.execute_iff.mp rest⟩
      next => cases rest
    next => cases rest
  next => cases rest

def run (p : Program) : Option (Log × Result) := do
  let (sep,h,a) ← load initial [] p.separator
  let (lim,t,b) ← load h a p.limit
  let (r,u) ← p.receiver.eval t
  let v ← borrow u r p.target
  apply b v r sep lim

def Ran (p : Program) (log : Log) (result : Result) :=
  ∃ sep h a lim t b r u v, Loaded initial [] p.separator sep h a ∧ Loaded h a p.limit lim t b ∧
    p.receiver.eval t = some (r,u) ∧ StringSplit.Borrow u r p.target v ∧
    Applied b v r sep lim log result

theorem ran (ok : run p = some (log,result)) : Ran p log result := by
  obtain ⟨⟨sep,h,a⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨lim,t,b⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,u⟩,recv,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,copy,call⟩ := Assign.bind_some_iff.mp rest
  exact ⟨sep,h,a,lim,t,b,r,u,v,loaded first,loaded second,recv,StringSplit.borrowed copy,
    applied call⟩

end JsProof.Test262.StringSplitOrder
