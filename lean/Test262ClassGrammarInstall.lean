import Test262ClassGrammarSyntax

/-!
Class definition reuses Classes.links, Layout.add and initLayer. Hidden
generators and public accessors use the same method allocation tables. A
nested constructor body is validated in its own lexical scope and deferred.
Programs that instantiate a class with a deferred nested body are excluded.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

def literalValue : Option Nat → Datum
  | none => .undef
  | some n => .number (.ofNat n)

def resultBody (v : Option Nat) : Body := {result := .value (.literal (literalValue v))}

def targetId (l : Layout) (e : Entry) : ObjectId :=
  if e.isStatic then l.ctor else l.proto

def descriptor (old : Option Descriptor) (getter : Bool) (id : ObjectId) : Option Descriptor :=
  match old,getter with
  | none,true => some (.accessor (some id) none false true)
  | none,false => some (.accessor none (some id) false true)
  | some (.accessor none setter false true),true =>
    some (.accessor (some id) setter false true)
  | some (.accessor getterId none false true),false =>
    some (.accessor getterId (some id) false true)
  | _,_ => none

def publicAccessor (l : Layout) (h : Store) (e : Entry) (getter : Bool) (b : Body) :
    Option (Layout × Store) := do
  let owner := targetId l e
  let obj ← h.node owner
  let key ← nameKey e.name
  let (id,next) := allocateCode l.ctor b h
  let desc ← descriptor (obj.own key) getter id
  return (l,← define next owner e.name desc)

def hiddenGenerator (l : Layout) (h : Store) (e : Entry) : Option (Layout × Store) := do
  let (id,next) := allocateGenerator l.ctor ⟨[],{}⟩ h
  let target := if e.isStatic then l.perClass else l.perInstance
  let methods ← mergeSlot e.name (.method id) target.methods
  return (l.update e.isStatic (fun layer => {layer with methods}),next)

def place (l : Layout) (h : Store) (e : Entry) : Option (Layout × Store) :=
  if e.ctor then some (l,h)
  else match e.form with
    | .field n =>
      l.add h ⟨e.isStatic,.field ⟨e.name,e.hidden,.value (.literal (literalValue n))⟩⟩
    | .ordinary _ =>
      l.add h ⟨e.isStatic,.method e.name (if e.hidden then .hidden else .ordinary) {}⟩
    | .generator _ =>
      if e.hidden then hiddenGenerator l h e
      else l.add h ⟨e.isStatic,.generator e.name ⟨[],{}⟩⟩
    | .getter n =>
      if e.hidden then l.add h ⟨e.isStatic,.method e.name .getter (resultBody n)⟩
      else publicAccessor l h e true (resultBody n)
    | .setter _ =>
      if e.hidden then l.add h ⟨e.isStatic,.method e.name .setter {}⟩
      else publicAccessor l h e false {}
    | .nested _ => none

def walk (l : Layout) (h : Store) : List Entry → Option (Layout × Store)
  | [] => some (l,h)
  | e::es => do
    let (next,after) ← place l h e
    walk next after es

inductive Placed : Layout → Store → List Entry → Layout → Store → Prop where
  | done : Placed l h [] l h
  | next : place l h e = some (l',h') → Placed l' h' es final after →
      Placed l h (e::es) final after

theorem placed {l h entries final after} (ran : walk l h entries = some (final,after)) :
    Placed l h entries final after := by
  induction entries generalizing l h with
  | nil => cases ran; exact .done
  | cons e es ih =>
    rw [walk] at ran
    obtain ⟨⟨_,_⟩,defined,rest⟩ := splitBind ran
    exact .next defined (ih rest)

def bindClass (d : Declaration) (l : Layout) (h : Store) : Store :=
  let installed : Installed := ⟨l.ctor,l.proto,[l.perInstance]⟩
  {h with extra := {h.extra with classes := (d.name,installed)::h.extra.classes}}

def Declaration.bound (d : Declaration) (h : Store) : Bool :=
  match lookup d.name h.extra.classes with
  | none => false
  | some c =>
    match h.node c.ctor,h.node c.proto with
    | some ctor,some proto =>
      decide (c.ctor ≠ c.proto ∧
        ctor.own prototypeKey = some (.data (.object c.proto) false false false) ∧
        proto.own constructorKey = some (.data (.object c.ctor) true false true))
    | _,_ => false

def Declaration.Bound (d : Declaration) (h : Store) : Prop :=
  ∃ c ctor proto, lookup d.name h.extra.classes = some c ∧
    h.node c.ctor = some ctor ∧ h.node c.proto = some proto ∧ c.ctor ≠ c.proto ∧
    ctor.own prototypeKey = some (.data (.object c.proto) false false false) ∧
    proto.own constructorKey = some (.data (.object c.ctor) true false true)

theorem Declaration.binding {d : Declaration} {h} (ready : d.bound h = true) : d.Bound h := by
  rw [bound] at ready
  split at ready
  · cases ready
  · rename_i c found
    split at ready
    · rename_i ctor proto first second
      exact ⟨c,ctor,proto,found,first,second,of_decide_eq_true ready⟩
    · cases ready

def Declaration.novel (d : Declaration) (old h : Store) : Bool :=
  match lookup d.name h.extra.classes with
  | none => false
  | some c =>
    (lookup d.name old.extra.classes).isNone &&
    (old.node c.ctor).isNone && (old.node c.proto).isNone

def Declaration.Fresh (d : Declaration) (old h : Store) : Prop :=
  ∃ c, lookup d.name h.extra.classes = some c ∧ lookup d.name old.extra.classes = none ∧
    old.node c.ctor = none ∧ old.node c.proto = none

theorem Declaration.created {d : Declaration} {old h} (ok : d.novel old h = true) :
    d.Fresh old h := by
  rw [novel] at ok
  split at ok
  · cases ok
  · rename_i c found
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨c,found,Option.isNone_iff_eq_none.mp ok.1.1,
      Option.isNone_iff_eq_none.mp ok.1.2,Option.isNone_iff_eq_none.mp ok.2⟩

def evaluate (h : Store) (d : Declaration) : Option Store := do
  let (layout,linked) ← links h none
  let (final,prepared) ← walk layout linked d.entries
  let (.normal (),after) ← initLayer (applyCode 1) final.ctor (bindClass d final prepared)
    final.perClass | none
  if d.bound after && d.novel h after then some after else none

def Evaluated (h : Store) (d : Declaration) (after : Store) : Prop :=
  ∃ layout linked final prepared,
    links h none = some (layout,linked) ∧
    Placed layout linked d.entries final prepared ∧
    initLayer (applyCode 1) final.ctor (bindClass d final prepared) final.perClass =
      some (.normal (),after) ∧ d.Bound after ∧ d.Fresh h after

theorem evaluated {h d after} (ok : evaluate h d = some after) : Evaluated h d after := by
  rw [evaluate] at ok
  obtain ⟨⟨layout,linked⟩,first,ok⟩ := splitBind ok
  obtain ⟨⟨final,prepared⟩,built,ok⟩ := splitBind ok
  obtain ⟨⟨result,done⟩,initialized,ok⟩ := splitBind ok
  cases result with
  | typeError | throwValue => cases ok
  | normal token =>
    cases token
    change (if d.bound done && d.novel h done then some done else none) = some after at ok
    split at ok
    · rename_i valid
      cases ok
      rw [Bool.and_eq_true] at valid
      exact ⟨_,_,_,_,first,placed built,initialized,Declaration.binding valid.1,
        Declaration.created valid.2⟩
    · cases ok

def loadClasses (h : Store) : List Declaration → Option Store
  | [] => some h
  | d::ds => do loadClasses (← evaluate h d) ds

inductive Loaded : Store → List Declaration → Store → Prop where
  | done : Loaded h [] h
  | next : Evaluated h d middle → Loaded middle ds after → Loaded h (d::ds) after

theorem loaded {h decls after} (ok : loadClasses h decls = some after) : Loaded h decls after := by
  induction decls generalizing h with
  | nil => cases ok; exact .done
  | cons d ds ih =>
    rw [loadClasses] at ok
    obtain ⟨_,first,rest⟩ := splitBind ok
    exact .next (evaluated first) (ih rest)
end JsProof.Test262.Classes.Grammar
