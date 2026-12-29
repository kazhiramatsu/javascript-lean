import Test262TemporalAliasMonth
import Test262TemporalMergeBag

/-!
Only literal data properties occur. The calendar property is the input
spelling even when the resulting instance stores a different calendar
ID. Calendar arithmetic checks the recovered month, code, local date
and clock. Month-day conversion uses a certified reference year.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

inductive Body where
  | dated (k : CalendarYear.Kind) (fields : Civil.Fields)
  | monthDay (code : Civil.Code) (day : Nat)
  deriving Lean.ToExpr

structure Bag where
  raw : Text
  body : Body
  deriving Lean.ToExpr

def Body.family : Body → Family
  | .dated k _ => k.family
  | .monthDay .. => .monthDay

def Body.property : Body → TemporalMerge.Source
  | .dated k f => fun
    | .timeZone => if k = .zoned then some (.text ISO.utcId) else none
    | .hour => (Civil.clockFor k).map fun t => .int t.hour
    | .minute => (Civil.clockFor k).map fun t => .int t.minute
    | a => TemporalMerge.property f a
  | .monthDay c d => TemporalMerge.property {monthCode := some c,day := some d}

def Bag.properties (b : Bag) : TemporalMerge.Source
  | .calendar => some (.text b.raw)
  | k => b.body.property k

def Body.convert (id : Alias.Id) (s : Civil.System) : Body → Option Data
  | .dated k f => do
    let v ← f.build s k
    extract (v.payload k)
  | .monthDay c d => do
    let y ← top id
    let ref ← choose s c d 8 y
    return .monthDay ref

def build (b : Bag) : Option Cell := do
  let id ← Alias.resolve b.raw
  let s ← id.system
  let out ← b.body.convert id s
  return ⟨out,id⟩

inductive Converted (s : Civil.System) : Body → Data → Prop where
  | dated {k f v d} (arithmetic : Civil.Resolved f s k v)
      (payload : d.payload = v.payload k)
      (view : Civil.decode s k v.place.year d.payload = some (v.read s k))
      (clock : Civil.clockNs d.payload = (v.read s k).time.map (fun t => (↑t.ns : Int))) :
      Converted s (.dated k f) d
  | monthDay {c d y m ref} (cert : Reference s c d y m ref) :
      Converted s (.monthDay c d) (.monthDay ref)

theorem converted {id : Alias.Id} {s : Civil.System} {a : Body} {out : Data}
    (ok : a.convert id s = some out) :
    Converted s a out ∧ out.payload.family = a.family ∧ out.payload.valid := by
  cases a with
  | dated k f =>
    obtain ⟨v,hit,ok⟩ := unpack ok
    have arithmetic := Civil.resolve hit
    have eq := extracted ok
    refine ⟨.dated arithmetic eq ?_ ?_,?_⟩
    · rw [eq]
      exact arithmetic.read.1
    · rw [eq]
      exact arithmetic.read.2
    · rw [eq]
      exact ⟨arithmetic.projection.family,arithmetic.projection.valid⟩
  | monthDay c d =>
    obtain ⟨y,_,ok⟩ := unpack ok
    obtain ⟨ref,hit,ok⟩ := unpack ok
    obtain ⟨i,m,h⟩ := reference hit
    cases ok
    exact ⟨.monthDay h,rfl,h.valid⟩

structure Built (b : Bag) (x : Cell) : Prop where
  key : Alias.Resolved CalendarId.all b.raw x.calendar
  provider : ∃ s, s.name = x.calendar.name ∧ Civil.ofName x.calendar.name = some s ∧
    Converted s b.body x.data
  family : x.family = b.body.family
  valid : x.valid

theorem built {b : Bag} {x : Cell} (ok : build b = some x) : Built b x := by
  obtain ⟨id,key,ok⟩ := unpack ok
  obtain ⟨s,env,ok⟩ := unpack ok
  obtain ⟨d,hit,ok⟩ := unpack ok
  cases ok
  obtain ⟨a,t⟩ := Alias.Id.provider env
  obtain ⟨valid,f,v⟩ := converted hit
  exact ⟨Alias.resolved key,⟨s,a,t,valid⟩,f,v⟩

end JsProof.Test262.TemporalAlias
