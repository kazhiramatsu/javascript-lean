import Test262RegExpTextCollectPart

/-! Verified replay of per-operation heap checkpoints. There is no
success assumption on the last check. The same proof certifies a
rejected postcondition and a successful Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect.Cuts
open StringScripts (World)

def propose (p : Program) : Option World → List Row → Option (List Delta)
  | _,[] => some []
  | none,_ => some []
  | some h,r :: rs => do
    let (d,t) ← capture p h r
    return d :: (← propose p t rs)

def plan (p : Program) := propose p (initial p.header) p.rows

structure Cursor where
  heap : Option World
  rows : List Row

def Cursor.advance (c : Cursor) (d : Delta) : Cursor :=
  match c.rows with
  | [] => c
  | _ :: rs => ⟨c.heap.bind d.last,rs⟩

def update (ds : List Delta) (n : Nat) := (ds.drop n).headD {}

def cursor (p : Program) (ds : List Delta) : Nat → Cursor
  | 0 => ⟨initial p.header,p.rows⟩
  | n+1 => (cursor p ds n).advance (update ds n)

inductive Phase where
  | collect | first | second | join

def actual (p : Program) (c : Cursor) (d : Delta) (phase : Phase) : Option Pair :=
  match c.heap,c.rows with
  | some h,r :: _ =>
    match phase with
    | .collect => drain p h r
    | .first => left p r (d.x h)
    | .second => right p r (d.x h) (d.y h)
    | .join => merge p r (d.y h) (d.z h)
  | _,_ => none

def claimed (c : Cursor) (d : Delta) (phase : Phase) : Option Pair :=
  match c.heap,c.rows with
  | some h,_ :: _ => some (match phase with
    | .collect => d.x h
    | .first => d.y h
    | .second => d.z h
    | .join => d.w h)
  | _,_ => none

def finish (c : Cursor) (d : Delta) : Option World :=
  match c.heap,c.rows with
  | some h,r :: _ => inspect (d.w h).2 (d.w h).1 r.expected
  | _,_ => c.heap

def pending (p : Program) (c : Cursor) :=
  c.heap.bind fun h => RegExpBorrowedText.execute (step p.body) p.header h c.rows

theorem stitch (p : Program) (c : Cursor) (d : Delta)
    (a : actual p c d .collect = claimed c d .collect)
    (b : actual p c d .first = claimed c d .first)
    (e : actual p c d .second = claimed c d .second)
    (f : actual p c d .join = claimed c d .join)
    (last : finish c d = (c.advance d).heap) :
    pending p c = pending p (c.advance d) := by
  obtain ⟨heap,rows⟩ := c
  cases rows with
  | nil => rfl
  | cons r rs =>
    cases heap with
    | none => rfl
    | some h =>
      have next := uncut (p := p) (h := h) (r := r) (x := d.x h) (y := d.y h)
        (z := d.z h) (w := d.w h) a b e f
      have checked : step p.body p.header h r = d.last h := by
        rw [step,next]
        exact last
      change RegExpBorrowedText.execute _ _ _ (r :: rs) = _
      rw [RegExpBorrowedText.execute,checked]
      rfl

def Part (p : Program) (ds : List Delta) (n : Nat) (phase : Phase) :=
  actual p (cursor p ds n) (update ds n) phase =
    claimed (cursor p ds n) (update ds n) phase

def Last (p : Program) (ds : List Delta) (n : Nat) :=
  finish (cursor p ds n) (update ds n) = (cursor p ds (n+1)).heap

def Pending (p : Program) (ds : List Delta) (n : Nat) (value : Bool) :=
  (pending p (cursor p ds n)).isSome = value

theorem resume {p ds n value}
    (a : Part p ds n .collect) (b : Part p ds n .first)
    (e : Part p ds n .second) (f : Part p ds n .join)
    (last : Last p ds n) (tail : Pending p ds (n+1) value) :
    Pending p ds n value := by
  unfold Pending
  rw [stitch p (cursor p ds n) (update ds n) a b e f last]
  exact tail

theorem checked {p ds value} (ok : Pending p ds 0 value) : check p = value := ok

end JsProof.Test262.RegExpTextCollect.Cuts
