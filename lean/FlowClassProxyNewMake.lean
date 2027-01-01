import FlowClassProxyNewLookup

/-! Both argument expressions run before the newTarget check.
    Failed creation does not write. A revocable proxy allocates
    its revoker first, then appends the cell containing its identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyCreate.NewFlow
open Objects
open GeneratorMeta (V key str flag)
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

abbrev Answer := Except Failure Entity

def pack (s : World) : CreationResult → Answer × World
  | .error f => (.error f,s)
  | .ok (v,t) => (.ok v,t)

def store (target handler : Entity) (cap : Shape) (revoker : Option ObjectId)
    (output : Nat → Entity) : Code Answer :=
  .read fun s =>
    let c := Cell.start cap target handler revoker
    .write {s with cells := s.cells ++ [c]} (.done (.ok (output s.cells.length)))

def freshRevoker : Code ObjectId :=
  emit fun s =>
    let (f,t) := s.core.fresh .builtIn revokerObject
    (f,{s with core := t})

def install (target handler : Entity) (cap : Shape) : Form → Code Answer
  | .constructor | .call => store target handler cap none .proxy
  | .revoker => freshRevoker.bind fun i => store target handler cap (some i) .revoker
  | .revocable => freshRevoker.bind fun i => store target handler cap (some i) .record

theorem installed (target handler cap form s) :
    effect (install target handler cap form) s =
      some (pack s (.ok (allocate s target handler cap form))) := by
  cases form <;> rfl

def makeProxy : Form → Option Entity → Option Entity → Code Answer
  | .call,_,_ => .done (.error .newTarget)
  | _,none,_ => .done (.error .primitiveTarget)
  | _,_,none => .done (.error .primitiveHandler)
  | f,some target,some handler =>
    (shape target).bind fun cap => install target handler cap f

theorem make_effect (f target handler s) :
    effect (makeProxy f target handler) s = (make s f target handler).map (pack s) := by
  cases f with
  | call => rfl
  | _ =>
    cases target with
    | none => rfl
    | some v =>
      cases handler with
      | none => rfl
      | some w =>
        have checked := shape_effect v s
        unfold Reads at checked
        dsimp only [makeProxy,make]
        rw [sequence,checked]
        cases s.shape v with
        | none => rfl
        | some cap => exact installed v w cap _ s

def request (c : Creation) : Code Answer :=
  (operand c.target).bind fun t =>
  (operand c.handler).bind fun h =>
  makeProxy c.form t h

theorem request_effect (c s) :
    effect (request c) s = (create s c).map (pack s) := by
  have first := operand_effect c.target s
  have last := operand_effect c.handler s
  unfold Reads at first last
  rw [request,sequence,first,create]
  cases s.operand c.target with
  | none => rfl
  | some t =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,last]
    cases s.operand c.handler with
    | none => rfl
    | some h => exact make_effect c.form t h s

theorem request_iff {c s result t} :
    Flow.Runs machine (request c) s result t ↔
    ∃ r, Creates s c r ∧ pack s r = (result,t) := by
  rw [Flow.Linear.runs_iff,request_effect]
  constructor
  · intro eq
    cases seen : create s c with
    | none => rw [seen] at eq; cases eq
    | some r =>
      rw [seen,Option.map_some] at eq
      exact ⟨r,create_iff.mp seen,Option.some.inj eq⟩
  · rintro ⟨r,ok,eq⟩
    rw [create_iff.mpr ok,Option.map_some,eq]

def bindName (x : String) (v : Entity) : Code Unit :=
  .read fun s =>
  insist (s.fresh x) <|
    .write {s with vars := (x,v)::s.vars} (.done ())

theorem bind_effect (x v s) :
    effect (bindName x v) s = (s.bind x v).map receipt := by
  rw [bindName,effect,World.bind]
  apply allow
  exact fun _ => rfl

def declaration (x : String) : Init → Code Unit
  | .data o => (object o).bind fun v => bindName x v
  | .create c => (request c).bind fun
    | .ok v => bindName x v
    | .error _ => .blocked "abrupt proxy declaration"

theorem declared (x init s) :
    effect (declaration x init) s = (declare s x init).map receipt := by
  cases init with
  | data o =>
    rw [declaration,declare]
    exact after (object_effect o s) (fun v => bind_effect x v s)
  | create c =>
    rw [declaration,sequence,request_effect,declare]
    cases create s c with
    | none => rfl
    | some out =>
      cases out with
      | error => rfl
      | ok r => rcases r with ⟨v,t⟩; exact bind_effect x v t

end JsProof.Test262.ProxyCreate.NewFlow
