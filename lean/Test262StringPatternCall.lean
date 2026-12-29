import Test262StringPatternRealm
import ObjectGlobalBindingRules

/-! ECMA-262 (2026) §§22.1.3.13 and 22.1.3.21. A regular expression
argument selects its inherited symbol hook with the original receiver
as its argument. A primitive first converts the receiver to a String,
then creates a fresh RegExp and invokes its symbol hook on that String.
Only the intrinsic methods are installed in this fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.StringPattern
open Objects
open Values (Text Datum)
open StringScripts (State World operations)
open RegExpMatch (Lookup)
open RegExpProtocol (Instance)

def create (pat : RegExpSyntax.Literal) (h : World) : Instance × World :=
  let (c,t) := RegExpCursor.create pat h
  (⟨c,pat.flags⟩,t)

structure Created (pat : RegExpSyntax.Literal) (h : World) (r : Instance) (t : World) : Prop where
  ran : create pat h = (r,t)
  fresh : h.node r.context.id = none
  node : t.node r.context.id = some StringFlags.literal
  code : r.context.code = pat.code
  flags : r.flags = pat.flags

theorem created (pat : RegExpSyntax.Literal) (h : World) :
    Created pat h (create pat h).1 (create pat h).2 :=
  let a := RegExpCursor.allocated pat h
  ⟨rfl,a.1,a.2.1,a.2.2,rfl⟩

def symbol (m : Method) (r : Instance) : Lookup :=
  ⟨r.context.id,m.kind.key,.object m.kind.index⟩

def library (r : Instance) :=
  RegExpCore.dispatch {RegExpThrow.ops [] with strings := operations}
    r.context.slots StringMatchIterator.builtinExec

def matchesOps (r : Instance) : Objects.RegExpMatches.Ops State :=
  {RegExpMatches.ops (some r) [] with
    exec := {library r with getter := StringFlags.getter (RegExpMatches.scope (some r))}}

def invoke (m : Method) (r : Instance) (h : World) (arg : Objects.Value) := do
  guard ((symbol m r).check h)
  let self := Objects.Value.object r.context.id
  match m with
  | .search => Objects.RegExpQuery.run (library r) h self arg
  | .matching => Objects.RegExpMatches.run (matchesOps r) h self arg

def Invoked (m : Method) (r : Instance) (h : World) (arg : Objects.Value)
    (out : Outcome State Objects.Value) :=
  (symbol m r).Read h ∧
  match m with
  | .search => Objects.RegExpQuery.Executed (library r) h (.object r.context.id) arg out
  | .matching => Objects.RegExpMatches.Executed (matchesOps r) h (.object r.context.id) arg out

theorem invoked (ok : invoke m r h arg = some out) : Invoked m r h arg out := by
  obtain ⟨_,hit,ran⟩ := Assign.bind_some_iff.mp ok
  refine ⟨RegExpMatch.Lookup.read (GeneratorMeta.guarded hit),?_⟩
  cases m with
  | search => exact Objects.RegExpQuery.run_iff.mp ran
  | matching => exact Objects.RegExpMatches.run_iff.mp ran

def source (h : World) (d : Datum) : Option (Outcome State Text) :=
  if d = .undef then some (.normal [],h)
  else Strings.toText operations h (.primitive d)

def Source (h : World) (d : Datum) (s : Text) (t : World) :=
  (d = .undef ∧ s = [] ∧ t = h) ∨ (d ≠ .undef ∧ Converted h (.primitive d) s t)

theorem sourced (ok : source h d = some (.normal s,t)) : Source h d s t := by
  unfold source at ok
  by_cases eq : d = .undef
  · rw [ite_eq_left eq] at ok
    cases ok;exact .inl ⟨eq,rfl,rfl⟩
  · rw [ite_eq_right eq] at ok
    exact .inr ⟨eq,Strings.coerce_iff.mp ok⟩

def compile (s : Text) : Option RegExpSyntax.Literal := do
  guard (charRange s && s.length ≤ 128)
  let (p,n,[]) ← RegExpSyntax.expression false s.length .empty 0 (s.map Char.ofNat) | none
  guard (decide (n = p.slots.length))
  return ⟨⟨p,n,false,false,false⟩,[]⟩

structure Compiled (s : Text) (pat : RegExpSyntax.Literal) : Prop where
  restricted : (charRange s && s.length ≤ 128) = true
  grammar : RegExpSyntax.expression false s.length .empty 0 (s.map Char.ofNat) =
    some (pat.code.pattern,pat.code.captures,[])
  slots : pat.code.captures = pat.code.pattern.slots.length
  plain : pat.flags = [] ∧ pat.code.global = false ∧ pat.code.sticky = false ∧ pat.code.fold = false

theorem compiled (ok : compile s = some pat) : Compiled s pat := by
  obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,n,xs⟩,read,ok⟩ := Assign.bind_some_iff.mp ok
  cases xs with
  | cons => cases ok
  | nil =>
    obtain ⟨_,slots,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨GeneratorMeta.guarded valid,read,of_decide_eq_true (GeneratorMeta.guarded slots),
      rfl,rfl,rfl,rfl⟩

inductive Pattern where
  | literal (pat : RegExpSyntax.Literal)
  | localVar
  | declared (id : String)
  | primitive (d : Datum)
  deriving Lean.ToExpr

def Uninitialized (name : String) :=
  let k := PrimitiveHome.key name
  ∀ (env : TopLevel.Env) (strict : Bool),
    TopLevel.find k env.locals = none → env.target.own k = none → env.target.extensible = true →
    ∃ next, env.declare (.script strict) k .variable = some next ∧
      next.read (.script strict) k = some .undef

theorem uninitialized (name : String) : Uninitialized name :=
  fun _ strict no fresh ext => ⟨_,TopLevel.declare_script no fresh ext strict,
    TopLevel.read_script no strict .undef⟩

def fallback (m : Method) (h : World) (recv : Objects.Value) (d : Datum) := do
  let (.normal s,t) ← Strings.toText operations h recv | none
  let (.normal p,u) ← source t d | none
  let (r,v) := create (← compile p) u
  invoke m r v (.primitive (.text s))

def Fallback (m : Method) (h : World) (recv : Objects.Value) (d : Datum)
    (out : Outcome State Objects.Value) :=
  ∃ s t p u pat r v, Converted h recv s t ∧ Source t d p u ∧ Compiled p pat ∧
    Created pat u r v ∧ Invoked m r v (.primitive (.text s)) out

theorem fellBack (ok : fallback m h recv d = some out) : Fallback m h recv d out := by
  obtain ⟨⟨c,t⟩,subject,ok⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal s =>
    obtain ⟨⟨a,u⟩,src,ok⟩ := Assign.bind_some_iff.mp ok
    cases a with
    | normal q =>
      obtain ⟨pat,parsed,ran⟩ := Assign.bind_some_iff.mp ok
      exact ⟨_,_,_,_,_,_,_,Strings.coerce_iff.mp subject,sourced src,compiled parsed,
        created pat u,invoked ran⟩
    | _ => cases ok
  | _ => cases ok

def perform (m : Method) (prior : Option Instance) (h : World) (recv : Objects.Value) :
    Pattern → Option (Outcome State Objects.Value)
  | .literal pat =>
    let (r,t) := create pat h
    invoke m r t recv
  | .localVar => do invoke m (← prior) h recv
  | .primitive d => fallback m h recv d
  | .declared _ => fallback m h recv .undef

inductive Performed (m : Method) (prior : Option Instance) (h : World) (recv : Objects.Value) :
    Pattern → Outcome State Objects.Value → Prop where
  | literal : Created pat h r t → Invoked m r t recv out → Performed m prior h recv (.literal pat) out
  | localVar : prior = some r → Invoked m r h recv out → Performed m prior h recv .localVar out
  | primitive : Fallback m h recv d out → Performed m prior h recv (.primitive d) out
  | declared {id : String} : Uninitialized id → Fallback m h recv .undef out →
      Performed m prior h recv (.declared id) out

theorem performed (ok : perform m prior h recv p = some out) :
    Performed m prior h recv p out := by
  cases p with
  | literal pat => exact .literal (created pat h) (invoked ok)
  | localVar =>
    obtain ⟨r,saved,ran⟩ := Assign.bind_some_iff.mp ok
    exact .localVar saved (invoked ran)
  | primitive d => exact .primitive (fellBack ok)
  | declared id => exact .declared (uninitialized id) (fellBack ok)

end JsProof.Test262.StringPattern
