import Test262SmMethodLiteralGenerated
import Test262CallActualFrame
import Test262SymbolPool
import Test262SmSuperUpdateLaw

/-!
Literal property creation, metadata and invocation. Partial getter and setter requests retain the other endpoint. The closure list is keyed by identity so redefining a property never rewrites an earlier function body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

/-- A slice retains the current object, one descendant or descriptor,
and all of its original and superseded closures. Each next slice begins
with a fresh literal. No comparison observes identity across slices. -/
def basis : Store :=
  let h := FunctionNew.start
  let parent := FunctionNew.functionParent.put (key "call") (.data (.object 5) true false true)
  let root := FunctionNew.root.put (key "hasOwnProperty") (.data (.object 4) true false true)
  ⟨((h.setNode 1 parent).setNode 0 root).nodes ++
    [fn 1 "hasOwnProperty" 1,fn 1 "call" 1],()⟩

inductive Body where
  | constant (v : V)
  | actual (formals : Nat)
  | self
  | identity
  | write (v : V)
  | expect (v : V)
  | empty
  | unbound
  deriving Lean.ToExpr

inductive Form where
  | ordinary | method | getter | setter
  deriving Lean.ToExpr

def Body.length : Body → Nat
  | .actual n => n
  | .identity | .write _ | .expect _ => 1
  | _ => 0

def Form.title (s : String) : Form → String
  | .getter => "get " ++ s
  | .setter => "set " ++ s
  | _ => s

def Form.request (i : Nat) : Form → Objects.Properties.Fields
  | .getter => {getter:=some (some i), enumerable:=some true, configurable:=some true}
  | .setter => {setter:=some (some i), enumerable:=some true, configurable:=some true}
  | _ => SmMethodYield.fields (.object i)

def Form.allocate (h : Store) (s : String) (n : Nat) (kind : Form) : Nat × Store :=
  match kind with
  | .ordinary => FunctionNew.ordinary h s n
  | _ => h.allocate (fn 1 (kind.title s) n)

theorem Form.fresh (h : Store) (s n) (kind : Form) :
    let pair := kind.allocate h s n
    h.node pair.1 = none ∧ ∃ f, pair.2.node pair.1 = some f ∧
      f.own (key "length") = some (.data (num n) false false true) ∧
      f.own (key "name") = some (.data (str (kind.title s)) false false true) ∧
      f.own (key "prototype") = match kind with
        | .ordinary => some (.data (.object h.nodes.length) true false false)
        | _ => none := by
  cases kind with
  | ordinary =>
    have done := FunctionNew.pair h s n
    exact ⟨done.2.2.1,_,done.2.2.2.2.1,rfl,rfl,rfl⟩
  | _ => exact ⟨h.allocate_fresh _,_,h.node_allocate _,rfl,rfl,rfl⟩

abbrev home := basis.nodes.length

structure State where
  heap : Store
  closures : List (Nat × Body)
  other : Option Nat

def start : State := ⟨(basis.allocate {prototype:=some 0}).2,[],none⟩

inductive Definition where
  | value (v : V)
  | callable (kind : Form) (name : String) (code : Body)
  deriving Lean.ToExpr

def prepare (s : State) : Definition → State × Objects.Properties.Fields
  | .value v => (s,SmMethodYield.fields v)
  | .callable kind name code =>
    let (i,h) := kind.allocate s.heap name code.length
    (⟨h,(i,code)::s.closures,s.other⟩,kind.request i)

def install (s : State) (k : Key) (d : Definition) : Option State := do
  let (a,req) := prepare s d
  let (.normal out,h) ← Objects.Properties.applyOne .object a.heap home k req | none
  guard (HarnessSelf.equal out (.object home))
  pure {a with heap:=h}

def Installed (s : State) (k : Key) (d : Definition) (t : State) :=
  let (a,req) := prepare s d
  Objects.Properties.Applies .object a.heap home k req (.normal (.object home),t.heap) ∧
    t.closures = a.closures ∧ t.other = a.other

theorem install_iff {s k d t} : install s k d = some t ↔ Installed s k d t := by
  unfold install Installed
  dsimp only
  constructor
  · intro ok
    obtain ⟨⟨out,h⟩,write,more⟩ := unpack ok
    cases out with
    | normal v =>
      obtain ⟨_,cmp,eq⟩ := unpack more
      have ident : v = .object home := (HarnessSelf.same_iff _ _).mp (guarded cmp)
      cases ident
      cases eq
      exact ⟨Objects.Properties.applyOne_iff.mp write,rfl,rfl⟩
    | _ => cases more
  · rintro ⟨ok,closures,other⟩
    exact repack (Objects.Properties.applyOne_iff.mpr ok)
      (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) (by rw [← closures,← other];rfl))

-- CallActual.Frame.object is the observable length and index projection.
-- No admitted method writes a formal or an indexed arguments property.
def snapshot (xs : List V) (n : Nat) := (CallActual.Frame.mk false n xs).object

theorem visible (xs : List V) (n : Nat) (strict : Bool) :
    let f := CallActual.Frame.mk strict n xs
    f.object = snapshot xs n ∧ f.object.own Assign.lengthKey = some (Objects.Arguments.size xs.length) ∧
      (strict = true → ∀ i, f.linked i = false) ∧
      (xs.length ≤ Arrays.maxLength → ∀ i, i < Arrays.maxLength →
        (f.parameter i).coherent (f.object.own (Assign.indexKey i))) :=
  ⟨rfl,CallActual.lengthDescriptor _,fun e i => by cases e; rfl,
    fun a _ b => CallActual.mapped a b⟩

def lookup (i : Nat) : List (Nat × Body) → Option Body
  | [] => none
  | (j,b)::xs => if i = j then some b else lookup i xs

def run (h : Store) (self : V) (xs : List V) : Body → Option (Outcome Unit V)
  | .constant v => some (.normal v,h)
  | .actual arity =>
    let (i,u) := h.allocate (snapshot xs arity)
    some (.normal (.object i),u)
  | .identity => some (.normal (xs.head?.getD .undef),h)
  | .self => do
    let .object i := self | none
    Objects.get deny h i (key "a") self 3
  | .write v => do
    let .object i := self | none
    let (.normal true,t) ← Objects.set deny h i (key "h") v self 3 | none
    pure (.normal .undef,t)
  | .expect v => do
    let [x] := xs | none
    guard (HarnessSelf.equal x v)
    pure (.normal .undef,h)
  | .empty => some (.normal .undef,h)
  | .unbound => none

def dispatch (s : State) (h : Store) (i : Nat) (self : V) (xs : List V) :=
  (lookup i s.closures).bind (run h self xs)

def hooks (s : State) : Calls Unit := fun i self xs h =>
  (dispatch s h i self xs).getD (.typeError,h)

def ops (s : State) : Invocation.Operations Unit where
  realm := ⟨0,fun _ => none,fun t _ _ => t⟩
  get h i k self := Objects.get (hooks s) h i k self 4
  callable _ i := (lookup i s.closures).isSome
  call := dispatch s

theorem forwarded {s h i k args j u v t}
    (read : Get (hooks s) h i k (.object i) 4 (.normal (.object j),u))
    (body : lookup j s.closures = some code)
    (result : run u (.object i) args code = some (v,t)) :
    Invocation.Invoked (ops s) h (.object i) k args (v,t) := by
  refine .method (.property rfl (get_iff.mp read)) (.called ?_ ?_)
  · exact congrArg Option.isSome body
  · exact repack body result

end JsProof.Test262.SmMethodLiteral
