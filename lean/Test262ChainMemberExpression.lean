import Test262ChainMemberNames
import Test262ChainMemberRange

/-!
Ordinary and computed names, tags, object and array literals, strict and sloppy calls with explicit receiver, scalar wrappers and the RegExp path consume the same heap. Each accepted comparison carries the corresponding chain execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)
open ChainCall (Memory Store)

abbrev Trail := List (Link V ChainCall.Argument)

inductive Source where
  | localVar (name : String)
  | make (result : ChainCall.Product)
  | list (x y : Nat)
  | name (kind : Names.Kind)
  | comma (discardObject : Bool) (n : Nat)
  deriving Lean.ToExpr

def Source.get (h : Store) : Source → Option (V × Store)
  | .localVar x => do pure (← ChainCall.lookup h x,h)
  | .make r => some (ChainCall.result h r)
  | .list x y =>
    let (i,t) := ChainCall.array h [num x,num y]
    some (.object i,t)
  | .name k =>
    let (i,t) := Names.make h k
    some (.object i,t)
  | .comma discard n =>
    let (i,t) := ChainCall.object h "a" (num n)
    some (if discard then .primitive .null else .object i,t)

theorem discarded (h : Store) (x : Nat) :
    let (i,t) := ChainCall.object h "a" (num x)
    Source.get h (.comma true x) = some (.primitive .null,t) ∧
    Source.get h (.comma false x) = some (.object i,t) ∧ h.node i = none ∧
    t.node i = some {prototype := some Brand.ordinary.prototype,properties := [(key "a",.fresh (num x))]} :=
  ⟨rfl,rfl,h.allocate_fresh {prototype := some Brand.ordinary.prototype,properties := [(key "a",.fresh (num x))]},h.node_allocate _⟩

def box := Objects.Assign.freshBox (fun _ => some Brand.string.prototype)
  (fun s _ _ => s : Memory → ObjectId → V → Memory)

def read (h : Store) (base raw receiver : V) : Option (Outcome Memory V) :=
  match base with
  | .primitive (.text _) => do
    let (.normal i,t) ← box h base | none
    ChainFlow.data t (.object i) raw receiver
  | _ => ChainFlow.data h base raw receiver

def ops := { ChainCall.ops with read := read }

theorem wrapped {h raw receiver out} {s : Text}
    (ok : read h (.primitive (.text s)) raw receiver = some out) :
    ∃ (i : ObjectId) (o : Object) (t : Store) (k : Key) (v : V),
      h.node i = none ∧ t.node i = some o ∧
      Objects.Assign.wrapper (fun _ => some Brand.string.prototype) (.primitive (.text s)) = some o ∧
      ChainFlow.keyOf raw = some k ∧ out = (.normal v,t) ∧
      ∀ calls, Objects.Get calls t i k receiver t.nodes.length (.normal v,t) := by
  obtain ⟨⟨c,t⟩,boxed,got⟩ := unpack ok
  obtain ⟨i,o,shape,eq,absent,made,_⟩ := Objects.Assign.freshBox_effect boxed
  cases eq
  obtain ⟨_,_,converted,eq,access⟩ := ChainFlow.data_get got
  exact ⟨i,o,t,_,_,absent,made,shape,converted,eq,access⟩

inductive Term where
  | follow (root : Source) (links : Trail)
  | call (n : Nat)
  | test (text : Text)
  deriving Lean.ToExpr

def evaluate (h : Store) : Term → Option (Outcome Memory V)
  | .follow source links => do
    let (v,t) ← source.get h
    run ops t (.value v) links
  | .call n => Receiver.invoke h n
  | .test arg => Range.test h arg

def Evaluated (h : Store) (e : Term) (out : Outcome Memory V) : Prop :=
  match e with
  | .follow source links => ∃ v t, source.get h = some (v,t) ∧ Runs ops t (.value v) links out
  | .call n => ∃ f, ChainCall.lookup h "fn" = some f ∧
      Runs Receiver.ops h (.property f (str "call") f) [.next false (.apply n)] out
  | .test arg => ∃ r c t, RegExpSyntax.literal "/[a-z]/" = some r ∧
      Range.make r h = (c,t) ∧ Runs (Range.ops c) t (.value (.object c.id)) (Range.links arg) out

theorem evaluated_iff {h e out} : evaluate h e = some out ↔ Evaluated h e out := by
  cases e with
  | follow source links =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,first,ran⟩ := unpack ok
      exact ⟨_,_,first,run_iff.mp ran⟩
    · rintro ⟨_,_,first,ran⟩
      exact repack first (run_iff.mpr ran)
  | call n =>
    constructor
    · intro ok
      obtain ⟨_,first,ran⟩ := unpack ok
      exact ⟨_,first,run_iff.mp ran⟩
    · rintro ⟨_,first,ran⟩
      exact repack first (run_iff.mpr ran)
  | test arg =>
    constructor
    · intro ok
      obtain ⟨r,c,t,lit,alloc,_,_,ran,_⟩ := Range.observed ok
      exact ⟨r,c,t,lit,alloc,ran⟩
    · rintro ⟨r,c,t,lit,alloc,ran⟩
      rw [evaluate,Range.test,lit]
      dsimp only [Bind.bind,Option.bind]
      rw [alloc]
      exact run_iff.mpr ran

inductive Command where
  | letValue (name : String) (r : ChainCall.Product)
  | compare (lhs : Datum) (expr : Term)
  deriving Lean.ToExpr

def act (h : Store) : Command → Option Store
  | .letValue name r =>
    let (v,u) := ChainCall.result h r
    some (ChainCall.bind u name v)
  | .compare expected term => do
    let (.normal (.primitive actual),t) ← evaluate h term | none
    guard (Harness.same expected actual = true)
    pure t

def Completed (h : Store) (cmd : Command) (t : Store) : Prop :=
  match cmd with
  | .letValue name r =>
    let (v,u) := ChainCall.result h r
    ChainCall.bind u name v = t
  | .compare expected term => Evaluated h term (.normal (.primitive expected),t)

theorem act_iff {h cmd t} : act h cmd = some t ↔ Completed h cmd t := by
  cases cmd with
  | letValue => exact ⟨Option.some.inj,congrArg some⟩
  | compare expected term =>
    constructor
    · intro ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      cases r with
      | normal v =>
        cases v with
        | primitive d =>
          obtain ⟨_,g,eq⟩ := unpack ok
          have same := (Harness.same_iff _ _).mp (allowed g)
          cases same; cases eq
          exact evaluated_iff.mp ran
        | _ => cases ok
      | _ => cases ok
    · intro history
      exact repack (evaluated_iff.mpr history) (repack (permit ((Harness.same_iff _ _).mpr rfl)) rfl)

def series (h : Store) : List Command → Option Store
  | [] => some h
  | cmd::rest => do series (← act h cmd) rest

inductive Series : Store → List Command → Store → Prop where
  | done : Series h [] h
  | more : Completed h cmd u → Series u rest t → Series h (cmd::rest) t

theorem series_iff {h commands t} : series h commands = some t ↔ Series h commands t := by
  induction commands generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons cmd rest ih =>
    constructor
    · intro ok
      obtain ⟨_,one,next⟩ := unpack ok
      exact .more (act_iff.mp one) (ih.mp next)
    · intro ok
      cases ok with
      | more one next => exact repack (act_iff.mpr one) (ih.mpr next)

end JsProof.Test262.ChainMember
