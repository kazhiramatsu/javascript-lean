import Test262TemporalYearRun

/-!
The counter lives on the Script global. Unrelated global properties,
all top-level lexical cells and the initial ordinary heap are preserved.
A concrete initial realm and global object witness the preconditions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalYear
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key str)
open TopLevel (Env)
open CountedLoop (Declared Runs Finished)

def bind (env : Env) (name : String) (v : Objects.Value) :=
  (env.push (key name) TopLevel.Kind.constant.initial).push (key name) ⟨some v,false⟩

def locals (o : Object) (p : Program) (id : ObjectId) (ref : Option ObjectId) : Env :=
  let a := bind ⟨o,[]⟩ "calendar" (str p.calendar.name)
  let b := if p.calendar.compact then a else bind a "options" (.object id)
  match ref with
  | none => b
  | some i => bind b "leapYears" (.object i)

def Constants (strict : Bool) (p : Program) (id : ObjectId) (ref : Option ObjectId) (env : Env) :=
  env.read (.script strict) (key "calendar") = some (str p.calendar.name) ∧
  (p.calendar.compact = false → env.read (.script strict) (key "options") = some (.object id)) ∧
  (∀ i, ref = some i → env.read (.script strict) (key "leapYears") = some (.object i)) ∧
  ∀ v, env.assign (.script strict) (key "calendar") v = none ∧
    (p.calendar.compact = false → env.assign (.script strict) (key "options") v = none) ∧
    (ref.isSome = true → env.assign (.script strict) (key "leapYears") v = none)

theorem constants (strict : Bool) (o : Object) (p : Program) (id : ObjectId)
    (ref : Option ObjectId) :
    Constants strict p id ref (locals o p id ref) ∧
    TopLevel.find (key "year") (locals o p id ref).locals = none ∧
    (locals o p id ref).target = o := by
  unfold locals Constants
  cases p.calendar.compact <;> cases ref
  · exact ⟨⟨rfl,fun _ => rfl,by intros;contradiction,fun _ =>
      ⟨rfl,fun _ => rfl,by intro;contradiction⟩⟩,rfl,rfl⟩
  · exact ⟨⟨rfl,fun _ => rfl,by intro j h;cases h;rfl,fun _ =>
      ⟨rfl,fun _ => rfl,fun _ => rfl⟩⟩,rfl,rfl⟩
  · exact ⟨⟨rfl,by intro;contradiction,by intros;contradiction,fun _ =>
      ⟨rfl,by intro;contradiction,by intro;contradiction⟩⟩,rfl,rfl⟩
  · exact ⟨⟨rfl,by intro;contradiction,by intro j h;cases h;rfl,fun _ =>
      ⟨rfl,by intro;contradiction,fun _ => rfl⟩⟩,rfl,rfl⟩

def initialization (r : Realm) (p : Program) (w : World S) :=
  if p.calendar.compact then w else w.push (options r) none

theorem preserves (r : Realm) (p : Program) (w : World S) :
    w.extendsHeap (initialization r p w) := by
  unfold initialization
  split
  · exact w.unchanged
  · exact w.push_preserves _ _

def Executed (strict : Bool) (p : Program) (r : Realm) (w : World S) (o : Object) : Prop :=
  let id := w.heap.nodes.length
  let initial := initialization r p w
  ∃ ref s env first finalEnd t,
    Allocate r initial p.expected.table ref s ∧ env = locals o p id ref ∧
    Constants strict p id ref env ∧ Declared env (key "year") strict p.start first ∧
    Runs strict (key "year") p.stop (Body strict r p ref) p.start first s finalEnd t ∧
    Finished env (key "year") strict p.stop finalEnd ∧ w.extendsHeap t ∧
    Invariant r p ref t

structure Verified (strict : Bool) (p : Program) : Prop where
  listed : p.target.Listed
  getter : p.property.name ∈ TemporalAPI.getters p.kind.family.name
  entered : p.start < p.stop
  every : ∀ y, p.start ≤ y → y < p.stop →
    p.calendar.valid p.kind y = true ∧
    Series.read p.calendar y p.property = p.expected.eval y
  execute : ∀ (S : Type) (r : Realm) (w : World S) (o : Object), Live r p w →
    o.own (key "year") = none → o.extensible = true → Executed strict p r w o

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  have years := (all_years.mp ok).2
  rw [check,Bool.and_eq_true,valid,Bool.and_eq_true,Program.known,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨known,prop⟩,safe,lt,le,_⟩,checks⟩ := ok
  refine ⟨TemporalBuiltin.listed known,TemporalGetter.member prop,lt,years,?_⟩
  intro S r w o live fresh openForWrite
  let initial := initialization r p w
  have start := preserves r p w
  obtain ⟨ref,s,created,here,e⟩ := allocate r initial p.expected.table
  have pre := World.append start e
  obtain ⟨fixed,missing,global⟩ := constants strict o p w.heap.nodes.length ref
  rw [← global] at fresh openForWrite
  obtain ⟨first,out,t,decl,run,finish,kept⟩ := CountedLoop.counted (closed strict r ref safe)
    strict checks (Nat.le_of_lt lt) (Nat.le_trans le (by decide)) missing fresh openForWrite
    (s:=s) ⟨live.keep pre,here⟩
  exact ⟨_,_,_,first,out,t,created,rfl,fixed,decl,run,finish,World.append pre (preserved run),kept⟩

theorem realized {strict : Bool} {p : Program} (h : Verified strict p) :
    Executed strict p Example.realm (Example.world p) {} :=
  h.execute Unit _ _ _ (Example.live p) rfl rfl

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalYear
