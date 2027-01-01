import FlowTemporalPrecisionResolve

/-!
Thread the lexical binding list through VM results. This makes a list
of declarations and comparisons usable as a prefix or a suffix with a
precisely identified intermediate heap and local environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

open TemporalDeltaComposition (spawned after_create)
variable {item : Instruction} {xs ys : List Instruction}

def instruction (strict : Bool) (ctx : Context) (r : TemporalInvalid.Realm)
    (fn : ObjectId) (loc : Env ObjectId) : Instruction → Code S (Env ObjectId)
  | .declare x src => (initial ctx r src).bind fun i => .done ((x,i)::loc)
  | .compare x y q => seq (invoke strict ctx r fn loc x y q) (.done loc)

def effect (strict : Bool) (ctx : Context) (r : TemporalInvalid.Realm)
    (fn : ObjectId) (loc : Env ObjectId) (dest : Env ObjectId)
    (w t : World S) : Instruction → Prop
  | .declare x src => src.family = ctx.family ∧
      ∃ i a, Built src a ∧ Created r w a i t ∧ (x,i)::loc = dest
  | .compare x y q => Invoked strict ctx r fn loc x y q w t ∧ loc = dest

theorem instruction_iff :
    Flow.Runs sys (instruction strict ctx r fn loc item) w dest t ↔
      effect strict ctx r fn loc dest w t item := by
  cases item with
  | declare x src =>
    rw [instruction,Flow.Runs.bind_iff,effect]
    constructor
    · rintro ⟨i,_,start,done⟩
      cases done
      obtain ⟨same,a,read,made⟩ := initial_iff.mp start
      exact ⟨same,i,a,read,made,rfl⟩
    · rintro ⟨same,i,a,read,made,rfl⟩
      exact ⟨i,t,initial_iff.mpr ⟨same,a,read,made⟩,.done⟩
  | compare x y q =>
    rw [instruction,seq_iff,effect]
    constructor
    · rintro ⟨_,called,done⟩
      cases done
      exact ⟨invoke_iff.mp called,rfl⟩
    · rintro ⟨invoked,rfl⟩
      exact ⟨_,invoke_iff.mpr invoked,.done⟩

def compile (strict : Bool) (ctx : Context) (r : TemporalInvalid.Realm)
    (fn : ObjectId) (loc : Env ObjectId) : List Instruction → Code S (Env ObjectId)
  | [] => .done loc
  | item::xs => (instruction strict ctx r fn loc item).bind fun next =>
    compile strict ctx r fn next xs

def Segment (strict : Bool) (ctx : Context) (r : TemporalInvalid.Realm)
    (fn : ObjectId) (loc : Env ObjectId) (xs : List Instruction)
    (w : World S) (dest : Env ObjectId) (t : World S) : Prop :=
  TemporalWorld.Trace (compile strict ctx r fn loc xs) w dest t

theorem append :
    Segment strict ctx r fn loc (xs ++ ys) w dest t ↔
      ∃ endLoc mid, Segment strict ctx r fn loc xs w endLoc mid ∧
        Segment strict ctx r fn endLoc ys mid dest t := by
  induction xs generalizing w loc with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun run => ⟨_,_,TemporalWorld.trace_iff.mpr .done,run⟩
    · rintro ⟨_,_,left,right⟩
      cases TemporalWorld.trace_iff.mp left
      exact right
  | cons item xs ih =>
    rw [Segment,List.cons_append,compile,TemporalWorld.bind_iff]
    constructor
    · rintro ⟨_,_,one,rest⟩
      obtain ⟨endLoc,mid,steps,tail⟩ := ih.mp rest
      exact ⟨endLoc,mid,TemporalWorld.bind_iff.mpr ⟨_,_,one,steps⟩,tail⟩
    · rintro ⟨endLoc,mid,left,right⟩
      rw [Segment,compile,TemporalWorld.bind_iff] at left
      obtain ⟨_,_,one,more⟩ := left
      exact ⟨_,_,one,ih.mpr ⟨_,_,more,right⟩⟩

def Executes (strict : Bool) (ctx : Context) (r : TemporalInvalid.Realm)
    (fn : ObjectId) (loc : Env ObjectId) (xs : List Instruction) (w z : World S) :=
  ∃ dest, Segment strict ctx r fn loc xs w dest z

theorem execution_iff : Executes strict ctx r fn loc xs w z ↔ Runs strict ctx r fn loc xs w z := by
  induction xs generalizing loc w with
  | nil =>
    exact ⟨fun ⟨_,run⟩ => (by cases TemporalWorld.trace_iff.mp run; exact .nil),
      fun run => by cases run; exact ⟨_,TemporalWorld.trace_iff.mpr .done⟩⟩
  | cons item xs ih =>
    constructor
    · rintro ⟨_,run⟩
      rw [Segment,compile,TemporalWorld.bind_iff] at run
      obtain ⟨_,_,one,more⟩ := run
      have h := instruction_iff.mp (TemporalWorld.trace_iff.mp one)
      cases item with
      | declare x src =>
        obtain ⟨same,_,_,read,made,rfl⟩ := h
        exact .declare same read made (ih.mp ⟨_,more⟩)
      | compare x y q =>
        obtain ⟨⟨_,_,_,_,left,right,helper,site,called⟩,rfl⟩ := h
        exact .compare left right helper site called (ih.mp ⟨_,more⟩)
    · intro run
      cases run with
      | declare same read made more =>
        obtain ⟨dest,tail⟩ := ih.mpr more
        refine ⟨dest,?_⟩
        rw [Segment,compile,TemporalWorld.bind_iff]
        exact ⟨_,_,TemporalWorld.trace_iff.mpr
          (instruction_iff.mpr ⟨same,_,_,read,made,rfl⟩),tail⟩
      | compare left right helper site called more =>
        obtain ⟨dest,tail⟩ := ih.mpr more
        refine ⟨dest,?_⟩
        rw [Segment,compile,TemporalWorld.bind_iff]
        exact ⟨_,_,TemporalWorld.trace_iff.mpr
          (instruction_iff.mpr ⟨⟨_,_,_,_,left,right,helper,site,called⟩,rfl⟩),tail⟩

end JsProof.Test262.TemporalPrecisionComposition
