import Test262SmClassHeritageCreate
import ObjectInvoke

/-!
Forward new.target through the explicit super call. Select a method on the fresh receiver or on the derived constructor, check its original home, execute its assignment, and observe the updated global in that store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassHeritage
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

open SmIntrinsicError (Ready Checked next)
open SmClassPrototype (Loop loop loop_iff)

open SmSuperSpread (Built builder build_iff)

def construct (base fn : Nat) (h : Store) : Option (Nat × Store) := do
  guard (SmSuperOnce.linked fn base ⟨h,none⟩)
  builder false [] h base [] fn

def Constructed (base fn : Nat) (h : Store) (i : Nat) (u : Store) :=
  TargetSuper.parent fn ⟨h,none⟩ = (.ok base,⟨h,none⟩) ∧ Built false [] h [] fn i u

theorem construct_iff {b f h i u} :
    construct b f h = some (i,u) ↔ Constructed b f h i u := by
  constructor
  · intro ok
    obtain ⟨_,hit,ran⟩ := unpack ok
    exact ⟨SmSuperOnce.linked_iff.mp (guarded hit),build_iff.mp ran⟩
  · rintro ⟨hit,ran⟩
    exact repack (held (SmSuperOnce.linked_iff.mpr hit)) (build_iff.mpr ran)

theorem Constructed.receiver {b f h i u} (ok : Constructed b f h i u) :
    TargetSuper.Ran f b (TargetSuper.args []) (builder false []) f
      ⟨h,none⟩ (.normal i,⟨u,some i⟩) ∧
    ∃ proto, Get deny h f (key "prototype") (.object f) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (i,u) ∧ h.node i = none := by
  obtain ⟨_,proto,t,read,allocated,new,tail⟩ := ok.2.effects
  have same : u = t := tail
  exact ⟨TargetSuper.super_enter (t:=⟨h,none⟩) (xs:=[]) ok.1 rfl rfl (build_iff.mpr ok.2),
    proto,read,by rw [same];exact allocated,new⟩

def resolve (i : Nat) : List Closure → Option Closure
  | [] => none
  | c::cs => if i = c.id then some c else resolve i cs

theorem registered {i cs c} (ok : resolve i cs = some c) : i = c.id ∧ c ∈ cs := by
  induction cs with
  | nil => cases ok
  | cons head tail ih =>
    rw [resolve] at ok
    split at ok
    next id => cases ok;exact ⟨id,.head _⟩
    next => exact ⟨(ih ok).1,.tail _ (ih ok).2⟩

def effect (h : Store) (m : ScriptMethod) : Option Store :=
  assign h global m.destination m.value

def ops (cs : List Closure) : Invocation.Operations Unit where
  realm := ⟨0,fun _ => none,fun t _ _ => t⟩
  get h i k self := Objects.get deny h i k self h.nodes.length
  callable _ i := (resolve i cs).isSome
  call h i _ xs := do
    guard xs.isEmpty
    let c ← resolve i cs
    let t ← effect h c.body
    pure (.normal .undef,t)

structure Request where
  name : String
  slot : String
  observed : V

def call (cs : List Closure) (h : Store) (receiver owner : Nat) (r : Request) : Option Store := do
  let .object i ← Indexed.read h receiver (key r.name) | none
  let () ← verify h owner r.name (.object i)
  let c ← resolve i cs
  guard (decide (c.owner = owner ∧ c.body.name = r.name ∧ c.body.destination = r.slot))
  let t ← effect h c.body
  let () ← verify t global r.slot r.observed
  pure t

structure Called (cs : List Closure) (h : Store) (receiver owner : Nat) (r : Request)
    (t : Store) : Prop where
  selected : ∃ i c, Indexed.read h receiver (key r.name) = some (.object i) ∧
    Indexed.read h owner (key r.name) = some (.object i) ∧ resolve i cs = some c ∧
    c.owner = owner ∧ c.body.name = r.name ∧ c.body.destination = r.slot ∧
    SmSuperOnce.Write (key c.body.destination) c.body.value h global t
  checked : Indexed.read t global (key r.slot) = some r.observed

theorem call_iff {cs h i o r t} : call cs h i o r = some t ↔ Called cs h i o r t := by
  constructor
  · intro ok
    obtain ⟨value,read,a⟩ := unpack ok
    cases value with
    | object j =>
      obtain ⟨⟨⟩,own,b⟩ := unpack a
      obtain ⟨c,lookup,d⟩ := unpack b
      obtain ⟨_,valid,e⟩ := unpack d
      obtain ⟨_,effect,f⟩ := unpack e
      obtain ⟨⟨⟩,seen,done⟩ := unpack f
      cases done
      obtain ⟨owner,title,dest⟩ := of_decide_eq_true (guarded valid)
      exact ⟨⟨_,_,read,verify_iff.mp own,lookup,owner,title,dest,assign_iff.mp effect⟩,verify_iff.mp seen⟩
    | _ => cases a
  · rintro ⟨⟨_,_,read,own,lookup,owner,title,dest,write⟩,seen⟩
    exact repack read (repack (verify_iff.mpr own) (repack lookup
      (repack (held (decide_eq_true ⟨owner,title,dest⟩))
        (repack (assign_iff.mpr write) (repack (verify_iff.mpr seen) rfl)))))

theorem Called.dispatch {cs h i o r t} (ok : Called cs h i o r t) :
    Invocation.Invoked (ops cs) h (.object i) (key r.name) [] (.normal .undef,t) ∧
      ∃ c ∈ cs, c.owner = o ∧ c.body.destination = r.slot ∧
        Get deny h i (key r.name) (.object i) h.nodes.length (.normal (.object c.id),h) ∧
        SmSuperOnce.Write (key r.slot) c.body.value h global t ∧
        Get deny t global (key r.slot) (.object global) t.nodes.length (.normal r.observed,t) := by
  obtain ⟨j,c,read,_,body,owner,_,slot,written⟩ := ok.selected
  obtain ⟨rfl,member⟩ := registered body
  have found := Indexed.get_data read deny
  refine ⟨.method (.property rfl (get_iff.mp found)) (.called (congrArg Option.isSome body) ?_),
    c,member,owner,slot,found,by rw [← slot];exact written,Indexed.get_data ok.checked deny⟩
  exact repack (x:=()) rfl (repack body (repack (assign_iff.mpr written) rfl))

def inspect (cs : List Closure) (b f owner : Nat) (r : Request) (h : Store) : Option Store := do
  let (i,t) ← construct b f h
  call cs t i owner r

def Inspected (cs : List Closure) (b f owner : Nat) (r : Request) (h t : Store) :=
  ∃ i u, Constructed b f h i u ∧ Called cs u i owner r t

theorem inspect_iff {cs b f owner r h t} :
    inspect cs b f owner r h = some t ↔ Inspected cs b f owner r h t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,made,found⟩ := unpack ok
    exact ⟨_,_,construct_iff.mp made,call_iff.mp found⟩
  · rintro ⟨_,_,made,found⟩
    exact repack (construct_iff.mpr made) (call_iff.mpr found)

end JsProof.Test262.SmClassHeritage
