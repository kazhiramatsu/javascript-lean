import Test262LiteralMethodRealm

/-!
The call frame binds this before parameter initialization. Slot lookup uses the captured names of the Script. This projection is for the fixed disjoint bindings in the reader. An omitted argument and an explicit undefined both trigger the default initializer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open AsyncActivation (bindThis Receiver)

inductive Body where
  | empty
  | reference
  | identity (defaulted : Bool)
  | capture
  | assign
  | constant (result : V)
  deriving Repr

structure Frame where
  id : ObjectId
  code : Closure Body
  self : V
  args : List V

inductive Phase where
  | parameter | suspend | body | report
  deriving DecidableEq, Repr

structure Memory where
  methods : Registry Body := []
  names : List (String × V) := []
  events : List Phase := []
  promises : Async.State Unit := {}
  results : List (ObjectId × Nat) := []

abbrev Store := Heap Memory

def initial : Store := {nodes := baseNodes,extra := {}}

def binding (x : String) : List (String × V) → Option V
  | [] => none
  | (k,v)::l => if x = k then some v else binding x l

def read (h : Store) (x : String) := binding x h.extra.names

def save (h : Store) (x : String) (v : V) : Store :=
  {h with extra := {h.extra with names := (x,v)::h.extra.names}}

def record (h : Store) (step : Phase) : Store :=
  {h with extra := {h.extra with events := h.extra.events ++ [step]}}

theorem saved (h : Store) (x : String) (v : V) : read (save h x v) x = some v := by
  change binding x ((x,v)::_) = _
  rw [binding,ite_eq_left rfl]

theorem other (h : Store) {x y : String} (v : V) (ne : x ≠ y) :
    read (save h y v) x = read h x := by
  change binding x ((y,v)::_) = _
  rw [binding,ite_eq_right ne]
  rfl

def add (h : Store) (name : Text) (c : Closure Body) : Option (ObjectId × Store) := do
  let (f,t) ← install h name c
  pure (f,{t with extra := {t.extra with methods := (f,c)::t.extra.methods}})

theorem added {h t name c f} (ok : add h name c = some (f,t)) :
    retrieve f t.extra.methods = some c ∧ t.extra.names = h.extra.names ∧
    t.extra.events = h.extra.events ∧ ∃ u, install h name c = some (f,u) ∧ t.nodes = u.nodes := by
  obtain ⟨⟨id,u⟩,built,ok⟩ := GeneratorMeta.unpack ok
  cases ok
  obtain ⟨s,res,defd⟩ := install_iff.mp built
  obtain ⟨_,_,_,_,_,frame⟩ := defd.applied
  have eq : s.extra = h.extra := by
    unfold reserve at res
    cases tag : c.kind.instanceBase <;> rw [tag] at res <;> cases res <;> rfl
  have names := congrArg Memory.names (frame.trans eq)
  have events := congrArg Memory.events (frame.trans eq)
  exact ⟨registered _ _,names,events,u,built,rfl⟩

def init (h : Store) (c : Closure Body) (args : List V) : Option (List V × Store) := do
  let first := args.head?.getD .undef
  match c.body with
  | .reference =>
    if first = .undef then do
      let v ← read h "await"
      pure ([v],record (save h "fromParam" v) .parameter)
    else pure ([first],h)
  | .identity defaulted =>
    if defaulted ∧ first = .undef then do pure ([← read h "yield"],h)
    else pure ([first],h)
  | _ => pure (args,h)

def enter (h : Store) (id : ObjectId) (recv : Receiver) (args : List V) :
    Option (Frame × Store) := do
  let c ← retrieve id h.extra.methods
  let self := bindThis globalId c.strict recv
  let (formals,t) ← init h c args
  pure (⟨id,c,self,formals⟩,t)

def Entered (h : Store) (id : ObjectId) (recv : Receiver) (args : List V) (f : Frame)
    (t : Store) : Prop :=
  retrieve id h.extra.methods = some f.code ∧ f.id = id ∧
    f.self = bindThis globalId f.code.strict recv ∧ init h f.code args = some (f.args,t)

theorem enter_iff {h id recv args f t} :
    enter h id recv args = some (f,t) ↔ Entered h id recv args f t := by
  constructor
  · intro ok
    obtain ⟨c,registered,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨⟨formals,s⟩,init,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact ⟨registered,rfl,rfl,init⟩
  · obtain ⟨i,c,self,xs⟩ := f
    change (retrieve id h.extra.methods = some c ∧ i = id ∧
      self = bindThis globalId c.strict recv ∧ _ = some (xs,t)) → _
    rintro ⟨existsFn,rfl,rfl,init⟩
    exact GeneratorMeta.repack existsFn (GeneratorMeta.repack init rfl)

theorem detached {h id args f t} (ok : Entered h id .absent args f t) :
    f.self = if f.code.strict then .undef else .object globalId := ok.2.2.1

theorem bound {h id args f t recv} (ok : Entered h id (.explicit recv) args f t) :
    f.self = .object recv := ok.2.2.1

def execute (h : Store) (f : Frame) : Option (V × Store) := do
  let t := record h .body
  match f.code.body with
  | .capture => pure (.undef,save t "thisValue" f.self)
  | .constant v => pure (v,t)
  | .empty => pure (.undef,t)
  | .identity _ => pure (← f.args.head?,t)
  | .reference => pure (.undef,save t "fromBody" (← read t "await"))
  | .assign =>
    let [a,b,c] := f.args | none
    pure (.undef,save (save (save t "arg1" a) "arg2" b) "arg3" c)

theorem arguments {h t} {f : Frame} {x a b c} (body : f.code.body = .assign)
    (args : f.args = [a,b,c]) (ok : execute h f = some (x,t)) :
    read t "arg1" = some a ∧ read t "arg2" = some b ∧ read t "arg3" = some c ∧
      (∀ name, name ≠ "arg1" → name ≠ "arg2" → name ≠ "arg3" → read t name = read h name) := by
  rw [execute,body,args] at ok
  cases ok
  refine ⟨?_,?_,saved ..,?_⟩
  · rw [other _ _ (by decide : "arg1" ≠ "arg3"),other _ _ (by decide : "arg1" ≠ "arg2"),saved]
  · rw [other _ _ (by decide : "arg2" ≠ "arg3"),saved]
  · intro name a b c
    rw [other _ _ c,other _ _ b,other _ _ a]
    rfl

end JsProof.Test262.LiteralMethod
