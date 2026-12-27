import Test262RegexpFlagsRealm

/-! Receiver creation and updates for direct flags access and borrowed
getter calls. The ordinary assignment branch uses [[Set]]. An empty
array and an empty object receive distinct fresh object identities.
The presence of either makes the corresponding flag truthy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.RegexpFlags
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)

abbrev Entries := List (Flag × Action)

def add (h : World) (i : ObjectId) (o : Object) (f : Flag) (body : Action) :=
  let (fn,t) := h.allocate {}
  let w := t.setNode i (o.put f.key (.accessor (some fn) none true true))
  {w with extra.hooks := (fn,body) :: w.extra.hooks}

def fields (i : ObjectId) : Entries → World → Option World
  | [],h => some h
  | (f,body) :: rest,h => do
    let o ← h.node i
    if o.own f.key = none then fields i rest (add h i o f body) else none

inductive Built (i : ObjectId) : Entries → World → World → Prop where
  | nil : Built i [] h h
  | cons : h.node i = some o → o.own f.key = none →
      Built i rest (add h i o f body) t → Built i ((f,body) :: rest) h t

theorem built (ok : fields i entries h = some t) : Built i entries h t := by
  induction entries generalizing h with
  | nil => cases ok; exact .nil
  | cons pair _ ih =>
    obtain ⟨f,body⟩ := pair
    obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next missing => exact .cons node missing (ih rest)
    next => cases rest

inductive Expr where
  | datum (d : Datum)
  | symbol
  | array
  | ordinary (props : Entries)
  | prototype
  | bound
  deriving Repr, Lean.ToExpr

def expr (h : World) : Expr → Option (Objects.Value × World)
  | .datum d => some (.primitive d,h)
  | .symbol => some (.symbol (13+h.extra.issued),{h with extra.issued := h.extra.issued+1})
  | .array => do
    let (i,t) := h.allocate (← Arrays.literal (some 1) [])
    return (.object i,t)
  | .ordinary entries => do
    let (i,t) := h.allocate (StringScripts.proto 0)
    return (.object i,← fields i entries t)
  | .prototype => some (.object StringFlags.prototype,h)
  | .bound => do return (.object (← h.extra.receiver),h)

inductive Evaluated (h : World) : Expr → Objects.Value → World → Prop where
  | datum : Evaluated h (.datum d) (.primitive d) h
  | symbol : Evaluated h .symbol (.symbol (13+h.extra.issued)) {h with extra.issued := h.extra.issued+1}
  | array : Arrays.literal (some 1) [] = some o → h.allocate o = (i,t) → h.node i = none →
      Evaluated h .array (.object i) t
  | ordinary : h.allocate (StringScripts.proto 0) = (i,u) → h.node i = none →
      Built i entries u t → Evaluated h (.ordinary entries) (.object i) t
  | prototype : Evaluated h .prototype (.object StringFlags.prototype) h
  | bound : h.extra.receiver = some i → Evaluated h .bound (.object i) h

theorem evaluated (ok : expr h arg = some (v,t)) : Evaluated h arg v t := by
  cases arg with
  | datum => cases ok; exact .datum
  | symbol => cases ok; exact .symbol
  | array =>
    let o := (Arrays.literal (some 1) []).getD {}
    cases ok
    exact .array (o:=o) rfl rfl (h.allocate_fresh o)
  | ordinary =>
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .ordinary rfl (h.allocate_fresh (StringScripts.proto 0)) (built hit)
  | prototype => cases ok; exact .prototype
  | bound =>
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .bound hit

def assign (h : World) (f : Flag) (arg : Expr) : Option World := do
  let i ← h.extra.receiver
  let (v,t) ← expr h arg
  let (.normal true,u) ← Objects.set getter t i f.key v (.object i) 3 | none
  return u

def Assigned (h : World) (f : Flag) (arg : Expr) (u : World) :=
  ∃ i v t, h.extra.receiver = some i ∧ Evaluated h arg v t ∧
    Objects.Set getter t i f.key v (.object i) 3 (.normal true,u)

theorem assigned (hit : assign h f x = some u) : Assigned h f x u := by
  obtain ⟨i,found,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨v,t⟩,ev,r⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,write,done⟩ := Assign.bind_some_iff.mp r
  split at done
  next => cases done; exact ⟨i,v,t,found,evaluated ev,set_iff.mpr write⟩
  next => cases done

def newPattern (h : World) (codes : Text) : ObjectId × World :=
  let (i,t) := h.allocate StringFlags.literal
  (i,{t with extra.scope.slots := (i,codes) :: t.extra.scope.slots})

theorem allocated (h : World) (codes : Text) :
    let out := newPattern h codes
    h.node out.1 = none ∧ out.2.node out.1 = some StringFlags.literal ∧
    StringFlags.original out.2.extra.scope out.1 = some codes := by
  refine ⟨h.allocate_fresh StringFlags.literal,h.node_allocate _,?_⟩
  let i := (h.allocate StringFlags.literal).1
  change ((List.find? (fun p => p.1 == i) ((i,codes) :: h.extra.scope.slots)).map Prod.snd) = _
  have eq : (i == i) = true := Nat.beq_refl _
  rw [List.find?_cons]
  dsimp only
  rw [eq]
  rfl

end JsProof.Test262.RegexpFlags
