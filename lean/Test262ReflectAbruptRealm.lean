import Test262ReflectAbruptSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectAbrupt
open Objects

def seed (h : Store) : Seed → Option (ObjectId × Store)
  | .empty => some (h.allocate empty)
  | .inheritFrom x => do
    let i ← localObject h x
    return h.allocate {prototype := some i}
  | .raisingKey =>
    let (f,t) := closure h
    some (t.allocate (empty.put Conversion.toStringKey (.fresh (.object f))))
  | .proxy name trap => do
    let target ← localObject h name
    let (f,t) := closure h
    let (handler,u) := t.allocate (empty.put (Reflection.Trap.event trap) (.fresh (.object f)))
    let (id,s) := u.allocate {}
    return (id,{s with extra := {s.extra with
      links := (id,(target,handler)) :: s.extra.links}})

theorem constructed {h t : Store} {id : ObjectId} {x : String} {trap : Reflection.Method}
    (ok : seed h (.proxy x trap) = some (id,t)) :
    ∃ target handler, localObject h x = some target ∧ live t id = .live target handler := by
  obtain ⟨target,found,more⟩ := Assign.bind_some_iff.mp ok
  cases more
  let pair := closure h
  let installed := pair.2.allocate
    (empty.put (Reflection.Trap.event trap) (.fresh (.object pair.1)))
  let n := installed.2.nodes.length
  refine ⟨target,installed.1,found,?_⟩
  change (match (List.lookup n ((n,(target,installed.1)) :: installed.2.extra.links)) with
    | some (i,j) => Proxies.Link.live i j
    | none => .ordinary) = _
  rw [List.lookup_cons,show (n == n) = true from Nat.beq_refl n]

def make (h : Store) (x : String) (spec : Seed) : Option Store := do
  guard (h.extra.locals.lookup x).isNone
  let (i,t) ← seed h spec
  return {t with extra := {t.extra with locals := (x,i) :: t.extra.locals}}

def field (setter : Bool) (f : ObjectId) : Objects.Properties.Fields :=
  if setter then {setter := some (some f)} else {getter := some (some f)}

def define (h : Store) (x : String) (key : Values.Text) (setter : Bool) : Option Store := do
  let i ← localObject h x
  let (f,t) := closure h
  let o ← t.node i
  let u ← Objects.Properties.define o (.string key) (field setter f)
  return t.setNode i u

theorem defined {h t : Store} {x : String} {key : Values.Text} {setter : Bool}
    (ok : define h x key setter = some t) :
    ∃ i f s o u, localObject h x = some i ∧ closure h = (f,s) ∧ s.node i = some o ∧
      Objects.Properties.Applied o (.string key) (field setter f) u ∧ t = s.setNode i u := by
  obtain ⟨i,knownName,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp next
  obtain ⟨u,changed,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨i,_,_,o,u,knownName,rfl,found,Objects.Properties.define_iff.mp changed,rfl⟩

def argument (h : Store) : Argument → Option (V × Store)
  | .literal d => some (.primitive d,h)
  | .symbol =>
    some (.symbol h.extra.symbols,{h with extra := {h.extra with symbols := h.extra.symbols+1}})
  | .empty =>
    let (i,t) := h.allocate empty
    some (.object i,t)
  | .name x => do
    let i ← h.extra.locals.lookup x
    return (.object i,h)

def evaluate : Store → List Argument → Option (List V × Store)
  | h,[] => some ([],h)
  | h,x::xs => do
    let (v,t) ← argument h x
    let (vs,u) ← evaluate t xs
    return (v::vs,u)

inductive Evaluated : Store → List Argument → List V → Store → Prop where
  | done : Evaluated h [] [] h
  | next : argument h x = some (v,t) → Evaluated t xs vs u → Evaluated h (x::xs) (v::vs) u

theorem evaluated_iff {h t : Store} {xs : List Argument} {vs : List V} :
    evaluate h xs = some (vs,t) ↔ Evaluated h xs vs t := by
  induction xs generalizing h vs with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,first,next⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨rest,u⟩,more,eq⟩ := Assign.bind_some_iff.mp next
      cases eq
      exact .next first (ih.mp more)
    · intro ok
      cases ok with
      | next first rest =>
        exact Assign.bind_some_iff.mpr ⟨_,first,Assign.bind_some_iff.mpr ⟨_,ih.mpr rest,rfl⟩⟩

end JsProof.Test262.ReflectAbrupt
