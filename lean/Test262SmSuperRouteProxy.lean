import Test262SmSuperRouteBase
import ObjectProxyInvokeLists
import ObjectProxyQueries

/-!
Live proxy construction. Missing construct forwards unchanged, while an installed arrow receives a fresh argument array, its handler and the original newTarget, and invokes the actual Reflect.construct list conversion.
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

structure Wrap where
  target : Nat
  owner : Nat
  trap : Nat

def Wrap.proxy (p : Wrap) := p.owner+1
def Wrap.links (p : Wrap) : Forward.Links Unit := fun _ i =>
  if i = p.proxy then .live p.target p.owner else .ordinary

def Wrap.method (p : Wrap) (name : String) : Forward.Lookup Unit :=
  Forward.ordinaryLookup deny (fun _ i => decide (i = p.trap)) (key name)

def Wrap.query (p : Wrap) : Forward.Queries Unit where
  links := p.links
  readMethod := p.method "get"
  hasMethod _ _ := none
  accessors := deny
  trap _ _ _ _ := none

def direct (e : Nat) : BoundForward.Build Unit := fun h f xs n => do
  let (i,t) ← plain e h f xs n
  pure (.normal i,t)

theorem direct_iff {e h f xs n i t} : direct e h f xs n = some (.normal i,t) ↔ Built e h f xs n i t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := unpack ok
    cases eq;exact plain_iff.mp hit
  · intro ok
    exact repack (plain_iff.mpr ok) rfl

-- Reflect.construct in the selected trap is restricted to its original
-- ordinary target and the actual derived constructor newTarget.
def enabled (target n : Nat) : Forward.Enabled Unit := fun _ i => decide (i = target ∨ i = n)

def targetMachine (p : Wrap) (e : Nat) : Forward.Machine Unit where
  links := p.links
  getApply _ _ := none
  getConstruct := p.method "construct"
  call _ _ _ _ := none
  build := direct e
  trap _ _ _ _ := none
  arrayPrototype := 4

def arrow (p : Wrap) (e n : Nat) : BoundForward.Call Unit := fun h f self args => do
  let .object owner := self | none
  let [.object g,.object j,.object t] := args | none
  guard (f = p.trap ∧ owner = p.owner ∧ g = p.target ∧ t = n)
  Reflection.Construct.run (enabled p.target n) (ArrayCallback.Dense.base deny)
    2 (Forward.construct (targetMachine p e) 1) h (.object g) (.object j) (some (.object t))

def machine (p : Wrap) (e n : Nat) : Forward.Machine Unit where
  links := p.links
  getApply _ _ := none
  getConstruct := p.method "construct"
  call _ _ _ _ := none
  build := direct e
  trap := arrow p e n
  arrayPrototype := 4

def result (p : Wrap) (e : Nat) (h : Store) (args : List V) (n : Nat) :=
  Forward.construct (machine p e n) 2 h p.proxy args n

theorem isLive (p : Wrap) (h : Store) : p.links h p.proxy = .live p.target p.owner := by
  rw [Wrap.links,ite_eq_left rfl]

theorem isTarget {p : Wrap} (h : Store) (different : p.target ≠ p.proxy) :
    p.links h p.target = .ordinary := by rw [Wrap.links,ite_eq_right different]

theorem forwarded {p : Wrap} {h : Store} (different : p.target ≠ p.proxy)
    (missing : p.method "construct" h p.owner = some (.normal none,h)) (e args n) :
    result p e h args n = direct e h p.target args n := by
  have absent : (machine p e n).getConstruct h p.owner = some (.normal none,h) := missing
  rw [result,Forward.forward_construct (m:=machine p e n) (isLive p h) absent,Forward.construct]
  exact Forward.only_ordinary (isTarget h different)

def site (h : Store) (args : List V) := Forward.listSite h 4 args

theorem reflected {p : Wrap} {args : List V} {h : Store} (different : p.target ≠ p.proxy)
    (length : args.length = 2) (e n) :
    let a := site h args
    Forward.Arguments h 4 args a.1 a.2 ∧
    arrow p e n a.2 p.trap (.object p.owner) [.object p.target,.object a.1,.object n] =
      (direct e a.2 p.target args n).map (Outcome.map Objects.Value.object) := by
  intro a
  have small : args.length ≤ Arrays.maxLength := by rw [length];decide
  have made := Forward.arguments h 4 args small
  have on : enabled p.target n a.2 p.target = true := decide_eq_true (.inl rfl)
  have valid : enabled p.target n a.2 n = true := decide_eq_true (.inr rfl)
  have pass := Forward.reflectConstruct (m:=targetMachine p e) (fuel:=1) deny on valid made.2.1 small
  have normal : Forward.construct (targetMachine p e) 1 a.2 p.target args n =
      direct e a.2 p.target args n := Forward.only_ordinary (isTarget a.2 different)
  change Reflection.Construct.run (enabled p.target n) (ArrayCallback.Dense.base deny) args.length
    (Forward.construct (targetMachine p e) 1) a.2 (.object p.target) (.object a.1)
    (some (.object n)) = (Forward.construct (targetMachine p e) 1 a.2 p.target args n).map _ at pass
  rw [length,normal] at pass
  refine ⟨made,?_⟩
  unfold arrow
  dsimp only
  simp only [guard,↓reduceIte,true_and]
  exact pass

theorem trapped {p : Wrap} {h : Store} (different : p.target ≠ p.proxy)
    (found : p.method "construct" h p.owner = some (.normal (some p.trap),h))
    {args : List V} (length : args.length = 2) (e n) :
    result p e h args n = direct e (site h args).2 p.target args n := by
  have small : args.length ≤ Arrays.maxLength := by rw [length];decide
  have sel := Forward.selected_construct (m:=machine p e n) (fuel:=1)
    (n:=n) (isLive p h) found small
  unfold result
  rw [sel.2]
  change (arrow p e n (site h args).2 p.trap (.object p.owner)
    [.object p.target,.object (site h args).1,.object n]).bind _ = _
  rw [(reflected (h:=h) different length e n).2]
  cases direct e (site h args).2 p.target args n with
  | none => rfl
  | some r =>
    cases r with
    | mk c u => cases c <;> rfl

end JsProof.Test262.SmSuperRoute
