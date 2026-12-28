import Test262RegExpCompileSplitOps

/-! Fresh var declarations precede literal evaluation. Either install an
own @@match accessor through the real descriptor conversion or allocate
a separate ordinary limit object with a valueOf function. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileSplit
open Objects
open Values (Text Number)
open StringScripts (World State proto matchKey)
open RegExpCompileAlias (put Put put_ok reference Read)
open RegExpMatch (resolve resolved Resolved)
open RegExpFlagError (getterField fn)
open RegExpSplitRealm (definers)

inductive Mode where
  | getter
  | limit (name : String) (n : Number)
  deriving Lean.ToExpr

def hooks (ident : ObjectId) : Properties.Hooks State :=
  ⟨StringScripts.getter,fun _ i => decide (i = ident)⟩

def define (h : World) (ident attr i : ObjectId) :=
  Properties.defineProperty .object (hooks ident) h 3 (.object i) matchKey (.object attr)

def limitObject (h : World) :=
  let (i,t) := h.allocate (proto 0)
  let (ident,u) := RegExpMatch.closure t
  let v := u.setNode i (proto 0 [(Conversion.valueOfKey,.fresh (.object ident))])
  (i,ident,v)

def path (name : String) (i : ObjectId) :=
  definers ++ [RegExpBirth.lookup name i] ++ RegExpProtocol.Kind.matches.name

def install (h : World) (name : String) (i : ObjectId) (s : Text) :
    Mode → Option (Site × World)
  | .getter => do
    if resolve h (path name i) then
      let (attr,ident,u) := getterField h
      let (.normal (.object j),t) ← define u ident attr i | none
      if j = i then some (⟨name,i,ident,s,.matching⟩,t) else none
    else none
  | .limit k n => do
    let (obj,ident,u) := limitObject h
    let t ← put (bindings u) k .undef obj
    return (⟨name,i,ident,s,.limit obj n⟩,t.heap)

inductive Installed (h : World) (name : String) (i : ObjectId) (s : Text) :
    Mode → Site → World → Prop where
  | getter : Resolved h (path name i) → RegExpAccessor.Allocated h attr ident u →
      define u ident attr i = some (.normal (.object i),t) →
      Installed h name i s .getter ⟨name,i,ident,s,.matching⟩ t
  | limit : h.allocate (proto 0) = (obj,v) → h.node obj = none →
      RegExpMatch.closure v = (ident,w) →
      u = w.setNode obj (proto 0 [(Conversion.valueOfKey,.fresh (.object ident))]) →
      Put (bindings u) k .undef obj t →
      Installed h name i s (.limit k n) ⟨name,i,ident,s,.limit obj n⟩ t.heap

theorem installed (ok : install h name i s mode = some (x,t)) :
    Installed h name i s mode x t := by
  cases mode with
  | getter =>
    rw [install] at ok
    split at ok
    next checks =>
      obtain ⟨⟨k,u⟩,write,done⟩ := Assign.bind_some_iff.mp ok
      split at done
      next j _ eq =>
        cases eq
        split at done
        next same =>
          subst j
          cases done
          exact .getter (resolved checks) (RegExpAccessor.allocated h) write
        next => cases done
      next => cases done
    next => cases ok
  | limit k n =>
    obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .limit rfl (h.allocate_fresh (proto 0)) rfl rfl (put_ok set)

structure Program where
  name : String
  initialPattern : Text
  mode : Mode
  replacement : Text
  subject : Text
  output : String
  goals : List (Key × Values.Datum)
  deriving Lean.ToExpr

def Program.declarations (p : Program) :=
  match p.mode with
  | .getter => [p.name,p.output]
  | .limit k _ => [p.name,k,p.output]

def setup (p : Program) : Option (Site × World) := do
  let a ← RegExpCompileAlias.declare (bindings initial) p.declarations
  let lit ← parseSource p.initialPattern
  let (c,t) := RegExpCursor.create lit.parsed a.heap
  let b ← put (bindings (writeSource t p.initialPattern)) p.name .undef c.id
  install b.heap p.name c.id p.replacement p.mode

def Ready (p : Program) (x : Site) (h : World) :=
  ∃ a lit c t b, RegExpCompileAlias.Declared (bindings initial) p.declarations a ∧
    parseSource p.initialPattern = some lit ∧
    RegExpCursor.create lit.parsed a.heap = (c,t) ∧ a.heap.node c.id = none ∧
    t.node c.id = some StringFlags.literal ∧ c.code = lit.parsed.code ∧
    Put (bindings (writeSource t p.initialPattern)) p.name .undef c.id b ∧
    Installed b.heap p.name c.id p.replacement p.mode x h

theorem ready (ok : setup p = some (x,h)) : Ready p x h := by
  obtain ⟨a,introVar,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨lit,good,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,bind,done⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨fresh,made,code⟩ := RegExpCursor.allocated lit.parsed a.heap
  exact ⟨a,lit,_,_,b,RegExpCompileAlias.declared introVar,good,rfl,fresh,made,code,
    put_ok bind,installed done⟩

end JsProof.Test262.RegExpCompileSplit
