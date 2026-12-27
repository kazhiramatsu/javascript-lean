import Test262PrivateScopeInstall

/-!
Each public field whose initializer is a nested class is evaluated on
its own receiver. Instance initializers therefore create a new class
even for two executions of the very same syntactic class expression.
Static initializers run once during class evaluation. The default
constructor creates an object with the prototype of the class selected
by the data-property path.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

structure Template where
  plan : Plan
  children : List Child
  deriving Repr

structure World where
  state : State
  templates : List (ObjectId × Template)
  deriving Repr

def World.withHeap (w : World) (h : Store) : World :=
  {w with state := {w.state with heap := h}}

def State.addLocal (s : State) (name : String) (oid : ObjectId) : State :=
  let h := s.heap
  {s with heap := {h with extra := {h.extra with locals := (name,oid)::h.extra.locals}}}

def Child.build (child : Child) (outer : List Scope) (receiver : ObjectId) (w : World) :
    Option World := do
  let (p,s) ← plan w.state outer child.entries
  let ready ← p.staticSide.run p.ctor p.ctor s
  let h ← define ready.heap receiver child.name (.fresh (.object p.ctor))
  return ⟨{ready with heap := h},(p.ctor,⟨p,[]⟩)::w.templates⟩

def installChildren (outer : List Scope) (receiver : ObjectId) (staticSide : Bool)
    (w : World) : List Child → Option World
  | [] => some w
  | child :: rest =>
    (if child.isStatic == staticSide then child.build outer receiver w else some w) >>= fun next =>
      installChildren outer receiver staticSide next rest

def Class.start (cl : Class) : Option World := do
  let (p,s) ← plan initial [] cl.entries
  let ready ← p.staticSide.run p.ctor p.ctor s
  let w : World := ⟨ready.addLocal cl.name p.ctor,[(p.ctor,⟨p,cl.children⟩)]⟩
  installChildren p.env p.ctor true w cl.children

def data (h : Store) (base : ObjectId) (name : String) : Option ObjectId := do
  let k ← nameKey name
  let some found ← search h base k h.nodes.length | none
  let .data (.object oid) .. := found.descriptor | none
  return oid

def Path.eval (p : Path) (h : Store) : Option ObjectId := do
  let base ← lookup p.root h.extra.locals
  match p.key with
  | none => return base
  | some key => data h base key

def Template.make (t : Template) (w : World) : Option (ObjectId × World) := do
  let (receiver,h) := w.state.heap.allocate {prototype := some t.plan.proto}
  let ready ← t.plan.instanceSide.run t.plan.ctor receiver {w.state with heap := h}
  let final ← installChildren t.plan.env receiver false {w with state := ready} t.children
  return (receiver,final)

def create (w : World) (name : String) (cls : Option Path) : Option World := do
  guard (lookup name w.state.heap.extra.locals |>.isNone)
  let (receiver,next) ← match cls with
    | none =>
      let (fresh,h) := w.state.heap.allocate {}
      some (fresh,w.withHeap h)
    | some path => do
      let ctor ← path.eval w.state.heap
      let t ← lookup ctor w.templates
      t.make w
  return {next with state := next.state.addLocal name receiver}

inductive InstalledChildren (outer : List Scope) (receiver : ObjectId) (flag : Bool) :
    World → List Child → World → Prop where
  | done : InstalledChildren outer receiver flag w [] w
  | skip : child.isStatic ≠ flag → InstalledChildren outer receiver flag w rest final →
      InstalledChildren outer receiver flag w (child :: rest) final
  | next : child.isStatic = flag → plan w.state outer child.entries = some (p,s) →
      p.ctor = w.state.heap.nodes.length → p.env = ⟨p.ctor,child.entries⟩ :: outer →
      p.staticSide.run p.ctor p.ctor s = some ready →
      define ready.heap receiver child.name (.fresh (.object p.ctor)) = some h →
      InstalledChildren outer receiver flag
        ⟨{ready with heap := h},(p.ctor,⟨p,[]⟩)::w.templates⟩ rest final →
      InstalledChildren outer receiver flag w (child :: rest) final

theorem children_installed {outer receiver flag w nested final}
    (ok : installChildren outer receiver flag w nested = some final) :
    InstalledChildren outer receiver flag w nested final := by
  induction nested generalizing w with
  | nil => cases ok; exact .done
  | cons child rest ih =>
    rw [installChildren] at ok
    obtain ⟨next,init,ok⟩ := splitBind ok
    split at init
    · rename_i yes
      rw [Child.build] at init
      obtain ⟨⟨p,s⟩,planned,init⟩ := splitBind init
      obtain ⟨ready,statics,init⟩ := splitBind init
      obtain ⟨h,defined,init⟩ := splitBind init
      cases init
      obtain ⟨ctor,_,env⟩ := fresh_scope planned
      exact .next (beq_iff_eq.mp yes) planned ctor env statics defined (ih ok)
    · rename_i no
      cases init
      exact .skip (fun eq => no (beq_iff_eq.mpr eq)) (ih ok)

inductive Ready (cl : Class) : World → Prop where
  | start : plan initial [] cl.entries = some (p,s) →
      p.ctor = 0 → p.env = [⟨p.ctor,cl.entries⟩] →
      p.staticSide.run p.ctor p.ctor s = some ready →
      InstalledChildren p.env p.ctor true
        ⟨ready.addLocal cl.name p.ctor,[(p.ctor,⟨p,cl.children⟩)]⟩ cl.children final →
      Ready cl final

theorem ready {cl : Class} {w} (ok : cl.start = some w) : Ready cl w := by
  rw [Class.start] at ok
  obtain ⟨⟨p,s⟩,planned,ok⟩ := splitBind ok
  obtain ⟨after,statics,ok⟩ := splitBind ok
  obtain ⟨ctor,_,env⟩ := fresh_scope planned
  exact .start planned ctor env statics (children_installed ok)

theorem constructed {t : Template} {w receiver next} (ok : t.make w = some (receiver,next)) :
    receiver = w.state.heap.nodes.length ∧
    ∃ state, t.plan.instanceSide.run t.plan.ctor receiver
      {w.state with heap := (w.state.heap.allocate {prototype := some t.plan.proto}).2} = some state ∧
      InstalledChildren t.plan.env receiver false {w with state := state} t.children next := by
  rw [Template.make] at ok
  obtain ⟨after,init,ok⟩ := splitBind ok
  obtain ⟨final,installed,ok⟩ := splitBind ok
  cases ok
  exact ⟨rfl,after,init,children_installed installed⟩

theorem data_get {h base name oid} (ok : data h base name = some oid) :
    ∃ k, nameKey name = some k ∧
      Get inert h base k (.object base) h.nodes.length (.normal (.object oid),h) := by
  rw [data] at ok
  obtain ⟨k,key,ok⟩ := splitBind ok
  obtain ⟨hit,s,ok⟩ := splitBind ok
  cases hit with
  | none => cases ok
  | some found =>
    rcases found with ⟨holder,desc⟩
    cases desc with
    | accessor => cases ok
    | data v w e c =>
      cases v with
      | object id =>
        cases ok
        refine ⟨k,key,get_iff.mpr ?_⟩
        rw [Objects.get,s]
        rfl
      | _ => cases ok
theorem newly_constructed {w name path next}
    (ok : create w name (some path) = some next) :
    ∃ ctor t state after, path.eval w.state.heap = some ctor ∧
      lookup ctor w.templates = some t ∧
      t.plan.instanceSide.run t.plan.ctor w.state.heap.nodes.length
        {w.state with heap := (w.state.heap.allocate {prototype := some t.plan.proto}).2} =
        some state ∧
      InstalledChildren t.plan.env w.state.heap.nodes.length false
        {w with state := state} t.children after ∧
      next = {after with state := after.state.addLocal name w.state.heap.nodes.length} := by
  rw [create] at ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨ctor,selected,ok⟩ := splitBind ok
  obtain ⟨t,template,ok⟩ := splitBind ok
  obtain ⟨⟨receiver,after⟩,made,ok⟩ := splitBind ok
  obtain ⟨fresh,state,setup,children⟩ := constructed made
  cases fresh
  cases ok
  exact ⟨ctor,t,state,after,selected,template,setup,children,rfl⟩
end JsProof.Test262.Classes.PrivateScope
