import Test262SmSuperRouteDispatch

/-!
Read the extends operand's prototype with the original proxy as receiver. The derived constructor links to that proxy while the instance prototype links to the target's ordinary prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRoute
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Proxies
open SmSuperDispatch (Form)

open Objects.Iteration

def Route.kind : Route → ClassDefinition.Callable
  | .proxy .. => .proxy .ordinary
  | _ => .ordinary

def Route.read (r : Route) : ClassDefinition.Reader Unit :=
  match r with
  | .proxy p .. => fun h f => Forward.read p.query (key "prototype") (.object f) 2 h f
  | _ => TargetSuper.inherited

def extra (h : Store) : Route → Bool
  | .proxy p .. => decide (p.target ≠ p.proxy) && absent h p.owner (key "get")
  | _ => true

def extendsReady (h : Store) (r : Route) :=
  extra h r && SmSuperSpread.method h r.target (key "prototype") (r.target-1)

theorem read_at {h : Store} {i k j}
    (read : Indexed.read h i k = some (.object j)) (self : V) :
    Get deny h i k self h.nodes.length (.normal (.object j),h) := by
  obtain ⟨hit,search,eq⟩ := unpack read
  cases hit with
  | none => cases eq
  | some d =>
    obtain ⟨_,desc⟩ := d
    cases desc with
    | accessor => cases eq
    | data => cases eq;exact ⟨_,search_iff.mpr search,.data⟩

theorem prototype {h r} (ready : extendsReady h r = true) :
    r.read h r.parent = some (.normal (.object (r.target-1)),h) := by
  obtain ⟨gate,found⟩ := Bool.and_eq_true_iff.mp ready
  have hit := read_at (SmSuperSpread.method_iff.mp found) (.object r.parent)
  cases r with
  | ordinary | via => exact get_iff.mp hit
  | proxy p _ _ =>
    obtain ⟨diff,miss⟩ := Bool.and_eq_true_iff.mp gate
    change Forward.read p.query (key "prototype") (.object p.proxy) 2 h p.proxy = _
    rw [Forward.get_forwards (q:=p.query) (isLive p h) (no_hook miss p)]
    exact (Forward.read_base (isTarget h (of_decide_eq_true diff))).mpr hit

def Route.parentPair (r : Route) : ClassDefinition.Parent :=
  ⟨r.parent,some (r.target-1)⟩

def Route.ops (r : Route) := r.kind.ops r.parent 1 r.read

theorem constructor (r : Route) : ClassDefinition.Constructible r.kind := by
  cases r with
  | ordinary | via => exact .ordinary
  | proxy => exact .proxy .ordinary

theorem selected {h r} (ok : extendsReady h r = true) :
    ClassDefinition.Selected r.ops h (.object r.parent) (.normal r.parentPair,h) := by
  exact ClassDefinition.select_iff.mp
    (ClassDefinition.through_get (ops:=r.ops) (v:=.object (r.target-1))
      ((ClassDefinition.gate_exact r.parent 1 r.read).mpr (constructor r)) (prototype ok))

def name : Form → String
  | .explicit => "instance"
  | .implicit => "defaultInstance"

def arity : Form → Nat
  | .explicit => 2
  | .implicit => 0

def child (h : Store) (r : Route) (form : Form) :=
  TargetSuper.fresh r.parentPair (name form) (arity form) h

def fresh (h : Store) := h.nodes.length+1

theorem parent_read (h : Store) (r : Route) (form : Form) :
    TargetSuper.parent (fresh h) ⟨child h r form,none⟩ = (.ok r.parent,⟨child h r form,none⟩) := by
  have ctor := (TargetSuper.materialized r.parentPair (name form) (arity form) h).2.2.2.1
  unfold TargetSuper.parent
  dsimp only [child,fresh]
  rw [ctor]
  rfl

def plan (r : Route) (fn : Nat) : SmSuperDispatch.Plan :=
  ⟨fn,fun x => if x = r.parent then some true else none,r.build⟩

theorem resolved (h : Store) (r : Route) (form : Form) :
    SmSuperDispatch.Resolves (plan r (fresh h)) ⟨child h r form,none⟩ r.parent true := by
  have ctor := (TargetSuper.materialized r.parentPair (name form) (arity form) h).2.2.2.1
  exact ⟨_,ctor,rfl,by unfold plan;dsimp only;rw [ite_eq_left rfl]⟩

end JsProof.Test262.SmSuperRoute
