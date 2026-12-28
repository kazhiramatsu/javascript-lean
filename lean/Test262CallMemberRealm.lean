import Test262CallMemberSyntax
import ObjectClassDefine

/-!
Fresh receiver and global object with ordinary property semantics. Successful accessor reads must enter the registered getter with the original receiver. Unsupported callback shapes and unsupported implicit boxing fail closed. Only foo may be the target of an explicit successful call in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallMember
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object Outcome)
open Objects.CallSequence (Argument Action Target dispatch reference member single)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Probe fresh globalId)

inductive Event where
  | direct
  | reference (base : ObjectId) (k : Key)
  | getter (receiver : ObjectId)
  | setter (receiver : ObjectId)
  | argument
  | callFoo
  | updated (base : ObjectId) (k : Key)
  deriving Repr, DecidableEq

structure Memory where
  valid : Bool := true
  trace : List Event := []
  foo : Option ObjectId := none
  obj : Option ObjectId := none
  get : Option (ObjectId × Nat) := none
  set : Option ObjectId := none

abbrev Store := Heap Memory
def bit (v : Bool) : V := .primitive (.flag v)
def initial : Store := {nodes := LiteralMethod.baseNodes,extra := {}}

def log (h : Store) (e : Event) : Store :=
  {h with extra := {h.extra with trace := h.extra.trace ++ [e]}}

def global (h : Store) (x : String) (v : V) :=
  LiteralMethod.put h globalId (key x) (.full (.data v true true false))

def allocateFoo (h : Store) : Option Store := do
  let (f,t) := h.allocate (fn GeneratorMeta.functionProto "foo" 0)
  let u ← global t "foo" (.object f)
  let w ← global u "fooCalled" (bit false)
  pure {w with extra := {w.extra with foo := some f}}

def allocateObject (h : Store) : Option Store := do
  let (i,t) := h.allocate fresh
  let u ← global t "o" (.object i)
  pure {u with extra := {u.extra with obj := some i}}

def install (h : Store) (n : Nat) : Option Store := do
  let i ← h.extra.obj
  let (g,t) := h.allocate (fn GeneratorMeta.functionProto "get" 0)
  let (s,u) := t.allocate (fn GeneratorMeta.functionProto "set" 1)
  let w ← LiteralMethod.put u i (key "bar") (.full (.accessor (some g) (some s) false false))
  pure {w with extra := {w.extra with get := some (g,n),set := some s}}

def prepare (p : Program) : Option Store := do
  let h ← if p.foo.isSome then allocateFoo initial else some initial
  let t ← if p.obj then allocateObject h else some h
  match p.accessor with
  | some n => install t n
  | none => pure t

def invalid (h : Store) : Outcome Memory V :=
  (.normal .undef,{h with extra := {h.extra with valid := false}})

def blocked : Objects.Calls Memory := fun _ _ _ h => invalid h

def update (h : Store) (i : ObjectId) (k : Key) : Option Store := do
  let (.normal true,t) ← Objects.set blocked h i k (bit true) (.object i) (h.nodes.length+1) | none
  guard t.extra.valid
  pure (log t (.updated i k))

theorem updated {h i k t} (ok : update h i k = some t) :
    ∃ u, Objects.Set blocked h i k (bit true) (.object i) (h.nodes.length+1) (.normal true,u) ∧
    t = log u (.updated i k) ∧ t.extra.valid = true := by
  obtain ⟨⟨ans,u⟩,write,ok⟩ := unpack ok
  cases ans with
  | normal b =>
    cases b with
    | false => cases ok
    | true =>
      obtain ⟨_,valid,ok⟩ := unpack ok
      cases ok
      exact ⟨u,Objects.set_iff.mpr write,rfl,GeneratorMeta.guarded valid⟩
  | _ => cases ok

def hook (f : ObjectId) (receiver : V) (args : List V) (h : Store) : Option (V × Store) := do
  let .object i := receiver | none
  match args with
  | [] =>
    let (g,n) ← h.extra.get
    guard (f == g)
    let t ← update (log h (.getter i)) i (key "barGetter")
    pure (num n,t)
  | [_] =>
    guard (h.extra.set == some f)
    let t ← update (log h (.setter i)) i (key "barSetter")
    pure (.undef,t)
  | _ => none

def hooks : Objects.Calls Memory := fun f receiver args h =>
  match hook f receiver args h with
  | some (v,u) => (.normal v,u)
  | none => invalid h

def get (h : Store) (i : ObjectId) (k : Key) (receiver : V) : Option (Outcome Memory V) := do
  let out ← Objects.get hooks (log h (.reference i k)) i k receiver (h.nodes.length+1)
  guard out.2.extra.valid
  pure out

theorem read {h i k receiver out} (ok : get h i k receiver = some out) :
    Objects.Get hooks (log h (.reference i k)) i k receiver (h.nodes.length+1) out ∧
    out.2.extra.valid = true := by
  obtain ⟨_,seen,ok⟩ := unpack ok
  obtain ⟨_,yes,ok⟩ := unpack ok
  cases ok
  exact ⟨Objects.get_iff.mpr seen,GeneratorMeta.guarded yes⟩

theorem getter {h f id v t} (ok : hook f (.object id) [] h = some (v,t)) :
    ∃ n, h.extra.get = some (f,n) ∧ v = num n ∧
      update (log h (.getter id)) id (key "barGetter") = some t := by
  obtain ⟨⟨g,n⟩,found,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  obtain ⟨_,done,ok⟩ := unpack ok
  cases ok
  have same := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded eq)
  subst g
  exact ⟨n,found,rfl,done⟩

def call (h : Store) (f : ObjectId) (_ : V) (args : List V) : Option (Outcome Memory V) := do
  guard (h.extra.foo == some f && args.isEmpty)
  let t ← update (log h .callFoo) globalId (key "fooCalled")
  pure (.normal .undef,t)

def ops : Objects.Invocation.Operations Memory :=
  ⟨⟨GeneratorMeta.objectProto,fun _ => none,fun s _ _ => s⟩,get,
   fun h i => h.extra.foo == some i,call⟩

theorem entered {h f receiver args out} (ok : call h f receiver args = some out) :
    ∃ t, update (log h .callFoo) globalId (key "fooCalled") = some t ∧ out = (.normal .undef,t) := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨t,step,ok⟩ := unpack ok
  cases ok
  exact ⟨t,step,rfl⟩

end JsProof.Test262.CallMember
