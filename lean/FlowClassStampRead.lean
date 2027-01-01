import FlowClassStampConstruct

/-! Resolve the bound object before an operation. The public-field
    profile permits direct reads from ordinary receivers only. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

variable {w t : World} {name target : String}

def empty (name : String) : Task Unit :=
  (allocate {}).bind fun id =>
    .read fun w => .write (w.bindObj name id) (.done ())

theorem empty_iff : Runs machine (empty name) w () t ↔ w.emptyObject name = t := by
  rw [empty,allocate_bind,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  exact ⟨fun h => h.2,fun eq => ⟨rfl,eq⟩⟩

def ordinary {α : Type} (id : ObjectId) (k : Task α) : Task α :=
  .read fun w =>
    if (lookup id w.routes).isNone then k else .blocked "unexpected proxy"

theorem ordinary_iff {id : ObjectId} {α : Type} {k : Task α} {a : α} :
    Runs machine (ordinary id k) w a t ↔ lookup id w.routes = none ∧ Runs machine k w a t := by
  rw [ordinary,Runs.read_iff]
  cases lookup id w.routes with
  | none => exact ⟨fun run => ⟨rfl,run⟩,fun ok => ok.2⟩
  | some => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

def wrap (name target : String) : Task Unit :=
  fetch (fun w => bound w.heap target) fun id =>
    ordinary id ((createProxy id false).bind fun proxy =>
      .read fun next => .write (next.bindObj name proxy) (.done ()))

theorem wrap_iff : Runs machine (wrap name target) w () t ↔ w.wrap name target = some t := by
  rw [wrap,fetch_iff,World.wrap]
  constructor
  · rintro ⟨id,link,more⟩
    obtain ⟨missing,more⟩ := ordinary_iff.mp more
    obtain ⟨_,_,made,last⟩ := Runs.bind_iff.mp more
    rw [Runs.read_iff,Runs.write_iff] at last
    cases last
    rw [link]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [missing,createProxy_iff.mp made]; rfl
  · intro ok
    obtain ⟨id,link,ok⟩ := splitBind ok
    cases route : lookup id w.routes with
    | some => rw [route] at ok; cases ok
    | none =>
      rw [route] at ok
      cases ok
      exact ⟨id,link,ordinary_iff.mpr ⟨route,Runs.bind_iff.mpr
        ⟨_,_,createProxy_iff.mpr rfl,.read (.write .done)⟩⟩⟩

def normalCall (q : Stamp.Call) : Task Datum :=
  (invoke q).bind fun
  | .normal d => .done d
  | _ => .blocked "unexpected method exception"

theorem normalCall_iff {q : Stamp.Call} {d : Datum} :
    Runs machine (normalCall q) w d t ↔ q.invoke w = some (.normal d,t) := by
  rw [normalCall,Runs.bind_iff]
  constructor
  · rintro ⟨status,_,called,last⟩
    cases status <;> cases last
    exact (invoke_iff _).mp called
  · exact fun ok => ⟨_,_,(invoke_iff _).mpr ok,.done⟩

def read (setup : Setup) : Stamp.Expr → Task Datum
  | .localRef name =>
    if setup.cell == some name then .read fun w => .done w.heap.extra.cell
    else fetch (fun w => lookup name w.saved) .done
  | .field target key =>
    fetch (fun w => bound w.heap target) fun id => ordinary id (readData id key)
  | .call q => normalCall q

theorem read_iff (setup : Setup) (expr : Stamp.Expr) :
    Implements machine (read setup expr) (fun w => expr.read setup w) := by
  intro w d t
  cases expr with
  | localRef name =>
    dsimp only [read,Stamp.Expr.read]
    split
    · rw [Runs.read_iff]; exact Implements.done _
    · rw [fetch_iff]
      constructor
      · rintro ⟨_,link,last⟩
        cases last
        rw [link]; rfl
      · intro ok
        obtain ⟨_,link,ok⟩ := splitBind ok
        cases ok
        exact ⟨_,link,.done⟩
  | field target key =>
    dsimp only [read,Stamp.Expr.read]
    rw [fetch_iff]
    constructor
    · rintro ⟨id,link,more⟩
      obtain ⟨missing,run⟩ := ordinary_iff.mp more
      obtain ⟨called,rfl⟩ := readData_iff.mp run
      rw [link]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [missing,called]; rfl
    · intro ok
      obtain ⟨id,link,ok⟩ := splitBind ok
      cases route : lookup id w.routes with
      | some => rw [route] at ok; cases ok
      | none =>
        rw [route] at ok
        obtain ⟨_,_,ok⟩ := splitBind ok
        obtain ⟨_,value,ok⟩ := splitBind ok
        cases ok
        exact ⟨id,link,ordinary_iff.mpr ⟨route,readData_iff.mpr ⟨value,rfl⟩⟩⟩
  | call q =>
    dsimp only [read,Stamp.Expr.read]
    rw [normalCall_iff]
    constructor
    · intro ok; rw [ok]; rfl
    · intro ok
      obtain ⟨⟨status,_⟩,called,last⟩ := splitBind ok
      cases status <;> cases last
      exact called

end JsProof.Test262.Classes.StampFlow
