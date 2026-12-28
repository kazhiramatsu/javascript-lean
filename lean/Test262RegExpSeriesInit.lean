import Test262RegExpSeriesRule

/-! The receiver and local bindings are created before the exec
function. A pre-existing result may have nested conversion objects.
Its optional index object is allocated first and stays distinct from
the empty result and the matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSeries
open Objects
open StringScripts (World proto getter)
open RegExpClosures (write read_back localVar)
open RegExpIterator (functionPrototype)
open RegExpMatchReject (put written)
open StringMatchIterator (builtinExec)
open RegExpResult (Frame)

inductive Plan where
  | branches (cases : Branches)
  | once (index : Option StringCast.Fields) (fields : RegExpResult.Fields)
  deriving Lean.ToExpr

inductive Rule where
  | branches (cases : Branches)
  | once (index : Option ObjectId) (result : ObjectId)

def index (h : World) : Option StringCast.Fields → Option (Option ObjectId × Frame)
  | none => some (none,RegExpResult.start h)
  | some fields => do
    let (.object i,t) ← StringCast.load ⟨h,[]⟩ (.object fields) | none
    return (some i,⟨t,[]⟩)

inductive Indexed (h : World) : Option StringCast.Fields → Option ObjectId → Frame → Prop where
  | none : Indexed h none none (RegExpResult.start h)
  | some : StringCast.Initialized ⟨h,[]⟩ (.object fields) (.object i) t →
      Indexed h (some fields) (some i) ⟨t,[]⟩

theorem indexed (ok : index h fields = some (i,t)) : Indexed h fields i t := by
  cases fields with
  | none => cases ok;exact .none
  | some fs =>
    rw [index] at ok
    obtain ⟨⟨v,u⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive | symbol => cases done
    | object => cases done;exact .some (StringCast.initialized made)

def prepare (name : String) (h : World) : Plan → Option (Rule × Frame)
  | .branches cases =>
    some (.branches cases,RegExpResult.start (write h name RegExpQuery.zero))
  | .once pre fields => do
    let (idx,x) ← index (write h name (flag false)) pre
    let (i,t) ← RegExpResult.literal RegExpResult.entry x fields
    return (.once idx i,t)

inductive Initialized (name : String) (h : World) : Plan → Rule → Frame → Prop where
  | branches : localVar (write h name RegExpQuery.zero) name = some RegExpQuery.zero →
      Initialized name h (.branches cases) (.branches cases)
        (RegExpResult.start (write h name RegExpQuery.zero))
  | once : localVar (write h name (flag false)) name = some (flag false) →
      Indexed (write h name (flag false)) pre idx x →
      RegExpResult.Literal RegExpResult.entry x fields i t →
      Initialized name h (.once pre fields) (.once idx i) t

theorem initialized (ok : prepare name h plan = some (rule,t)) :
    Initialized name h plan rule t := by
  cases plan with
  | branches => cases ok;exact .branches (read_back ..)
  | once pre fields =>
    rw [prepare] at ok
    obtain ⟨⟨idx,x⟩,made,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,y⟩,built,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact .once (read_back ..) (indexed made) (RegExpResult.built built)

structure Context where
  source : RegExpProtocol.Instance
  fn : ObjectId
  name : String
  methods : StringCast.Registry
  rule : Rule

def Context.rx (x : Context) := x.source.context.id

def setup (pat : RegExpSyntax.Literal) (name : String) (plan : Plan) :
    Option (Context × World) := do
  let (c,h) := RegExpCursor.create pat RegExpProtocol.initial
  let (rule,x) ← prepare name h plan
  let (fn,t) := RegExpResult.closure x
  if fn = builtinExec then none
  else
    let u ← put t c.id RegExpExec.execKey (.object fn)
    return (⟨⟨c,pat.flags⟩,fn,name,x.env.methods,rule⟩,u)

def Ready (pat : RegExpSyntax.Literal) (name : String) (plan : Plan)
    (c : Context) (u : World) :=
  ∃ h x t, RegExpCursor.create pat RegExpProtocol.initial = (c.source.context,h) ∧
    c.source.flags = pat.flags ∧ Initialized name h plan c.rule x ∧
    RegExpResult.closure x = (c.fn,t) ∧ x.heap.node c.fn = none ∧ c.fn ≠ builtinExec ∧
    c.methods = x.env.methods ∧ c.name = name ∧
    Objects.Set getter t c.rx RegExpExec.execKey (.object c.fn) (.object c.rx) 3 (.normal true,u)

theorem ready (ok : setup pat name plan = some (c,u)) : Ready pat name plan c u := by
  rw [setup] at ok
  dsimp only at ok
  obtain ⟨⟨rule,x⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next => cases rest
  next fresh =>
    obtain ⟨t,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨_,x,_,rfl,rfl,initialized made,rfl,x.heap.allocate_fresh (proto functionPrototype),
      fresh,rfl,rfl,written set⟩

end JsProof.Test262.RegExpSeries
