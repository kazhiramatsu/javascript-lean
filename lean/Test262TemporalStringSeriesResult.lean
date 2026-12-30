import Test262TemporalStringSeriesData

/-!
Successful results tie every observed field to a computed coordinate
or balanced duration. A syntactically unrecognized argument supplies no
evidence for an expected exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
variable {S : Type} {w t u v : World S} {s : Signature} {z : Bool} {r : Realm}
  {p : Program} {a : Anchor} {q : Probe} {as : List Anchor} {x : Text} {b c : Point}
  {i j k : ObjectId} {strict : Bool}

theorem converted (ok : a.valid z = true) :
    TemporalRound.Converted (a.input z) (PointValue z a.point) := by
  simp only [Anchor.valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨good,either⟩,_⟩,fixed⟩ := ok
  refine ⟨TemporalConstruct.exact_args ?_,?_,?_,StringSeries.Point.valid good⟩
  · cases z <;> rfl
  · cases z with
    | false =>
      have h := either.resolve_left (by decide)
      unfold PointValue
      rw [h]
      have read : (a.input false).evaluate = some (.instant a.point.ns) := by
        have same : TemporalConstruct.convert (a.input false).args (a.input false).family =
            some (.instant a.point.ns) := rfl
        have f : (a.input false).args.all Literal.safe = true := rfl
        have proof : (Payload.instant a.point.ns).family = (a.input false).family ∧
            (Payload.instant a.point.ns).valid = true := ⟨rfl,good⟩
        unfold Input.evaluate
        rw [f,same]
        change (guard ((Payload.instant a.point.ns).family = (a.input false).family ∧
          (Payload.instant a.point.ns).valid = true) : Option Unit).bind
            (fun _ => some (Payload.instant a.point.ns)) = _
        rw [guard,ite_eq_left proof]
        rfl
      change (a.input false).evaluate.map (fun v => (⟨v,0⟩ : TemporalRound.Point)) = _
      rw [read];rfl
    | true =>
      change (do
        let delta ← TemporalRound.fixed (label a.point.zone)
        return (⟨.zonedUTC a.point.ns,delta⟩ : TemporalRound.Point)) = _
      rw [fixed];rfl
  · cases z <;> rfl

def signed (q : Probe) (base other : Point) :=
  if q.later then StringSeries.compare base other else StringSeries.compare other base

def stampOK (s : Signature) (v : Point) (epoch : Option Int) (zone : Option Text) :=
  (epoch.isSome || zone.isSome) && epoch.all (fun n => decide (n = v.ns)) &&
  zone.all (fun name => s.zoned && decide (name = label v.zone))

def span (s : Signature) (l r : Point) := difference s.zoned (decide (s.op = .since)) l r

def agrees (s : Signature) (as : List Anchor) (q : Probe) (b : Point) :=
  match s.op, q.expect, find q.peer as with
  | .create,.stamp ns name,_ => stampOK s b ns name
  | .compare,.sign n,some a => decide (signed q a.point b = n ∧ n.natAbs ≤ 1)
  | .equal,.truth truth,some a => decide (equal s.zoned a.point b = truth)
  | .since,.span xs,some a | .until,.span xs,some a =>
    let d := span s a.point b
    (Payload.duration d).valid && TemporalHelpers.check (.duration d) .duration xs
  | _,_,_ => false

def matchesResult (s : Signature) (as : List Anchor) (q : Probe) : StringSeries.Result → Bool
  | .invalid _ => match q.expect with
    | .range => true
    | _ => false
  | .valid b => validInstant b.ns && agrees s as q b

def permitted (s : Signature) (as : List Anchor) (x : Text) (q : Probe) :=
  q.permitted s as &&
    (StringSeries.parse s.zoned q.policy.ignored x).any (matchesResult s as q)

structure Trial (s : Signature) (as : List Anchor) (x : Text) (q : Probe)
    (result : StringSeries.Result) : Prop where
  arguments : q.permitted s as = true
  input : Parsed s.zoned q.policy.ignored x result
  observation : matchesResult s as q result = true

theorem trial (ok : permitted s as x q = true) : ∃ out, Trial s as x q out := by
  obtain ⟨allowed,proof⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : StringSeries.parse s.zoned q.policy.ignored x with
  | none => rw [hit] at proof;cases proof
  | some v =>
    rw [hit] at proof
    exact ⟨v,allowed,StringSeries.parsed_iff.mp hit,proof⟩

end JsProof.Test262.TemporalStringSeries
