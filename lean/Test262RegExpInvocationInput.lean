import Test262RegExpInvocationCall

/-! Allocate the conversion object before the callback.
The function may be reached only through a successful ordinary write
to exec followed by a resolved symbolic call on this receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvocation
open Objects
open Values (Text Datum)
open StringScripts (World proto)
open RegExpClosures (localVar)
open RegExpExecArguments (counted Saw saw read)
open RegExpMatchReject (put written)
open RegExpIterator (functionPrototype)
open RegExpMatch (Resolved resolve resolved)
open StringMatchIterator (builtinExec)

inductive Method where
  | matches
  | replace (s : Text)
  deriving Lean.ToExpr

def Method.kind : Method → RegExpProtocol.Kind
  | .matches => .matches
  | .replace _ => .replace

structure Program where
  source : RegExpSyntax.Literal
  fields : StringCast.Fields
  names : Names
  method : Method
  count : Datum
  length : Datum
  item : Datum
  deriving Lean.ToExpr

structure Site where
  context : Context
  receiver : World
  arg : Objects.Value

def start (p : Program) := RegExpCursor.create p.source RegExpProtocol.initial
def frame (p : Program) : StringCast.Frame := ⟨init (start p).2 p.names,[]⟩

def setup (p : Program) : Option Site := do
  let (arg,x) ← StringCast.load (frame p) (.object p.fields)
  let i := (start p).1.id
  let (fn,u) := x.heap.allocate (proto functionPrototype)
  let t ← put u i RegExpExec.execKey (.object fn)
  if fn ≠ builtinExec ∧ resolve t (p.method.kind.path i) = true then
    return ⟨⟨i,fn,p.names,p.source,x.methods⟩,t,arg⟩
  else none

def Ready (p : Program) (b : Site) :=
  ∃ x fn u, StringCast.Initialized (frame p) (.object p.fields) b.arg x ∧
    x.heap.allocate (proto functionPrototype) = (fn,u) ∧ x.heap.node fn = none ∧
    Objects.Set StringScripts.getter u (start p).1.id RegExpExec.execKey (.object fn)
      (.object (start p).1.id) 3 (.normal true,b.receiver) ∧
    Resolved b.receiver (p.method.kind.path (start p).1.id) ∧
    b.context = ⟨(start p).1.id,fn,p.names,p.source,x.methods⟩ ∧
    b.context.fn ≠ builtinExec

theorem ready (ok : setup p = some b) : Ready p b := by
  obtain ⟨⟨arg,x⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  obtain ⟨t,set,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next valid =>
    cases done
    exact ⟨x,_,_,StringCast.initialized made,rfl,x.heap.allocate_fresh (proto functionPrototype),
      written set,resolved valid.2,rfl,valid.1⟩
  next => cases done

def observe (p : Program) (c : Context) (h : World) : Bool :=
  match localVar h p.names.args with
  | some (.object i) =>
    (counted h p.names.count p.count && decide (localVar h p.names.self = some (.object c.id))) &&
      (read h i Assign.lengthKey p.length && read h i RegExpExec.zeroKey p.item)
  | _ => false

structure Observed (p : Program) (c : Context) (h : World) : Prop where
  count : ∃ d, localVar h p.names.count = some (.primitive d) ∧ Harness.same d p.count = true
  self : localVar h p.names.self = some (.object c.id)
  arguments : ∃ i, localVar h p.names.args = some (.object i) ∧
    Saw h i Assign.lengthKey p.length ∧ Saw h i RegExpExec.zeroKey p.item

theorem observed (ok : observe p c h = true) : Observed p c h := by
  unfold observe at ok
  cases arg : localVar h p.names.args with
  | none => rw [arg] at ok;cases ok
  | some value =>
    rw [arg] at ok
    cases value with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨n,self⟩ := Bool.and_eq_true_iff.mp first
      obtain ⟨length,entry⟩ := Bool.and_eq_true_iff.mp last
      refine ⟨?_,of_decide_eq_true self,⟨i,arg,saw length,saw entry⟩⟩
      unfold counted at n
      cases hit : h.extra.read p.names.count with
      | none => rw [hit] at n;cases n
      | some value =>
        rw [hit] at n
        cases value with
        | object | symbol => cases n
        | primitive v => exact ⟨v,hit,n⟩

end JsProof.Test262.RegExpInvocation
