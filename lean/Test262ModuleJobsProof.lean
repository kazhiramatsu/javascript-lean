import Test262ModuleJobsRun

/-!
Derivations for the two schedules. Every successful await in the
body has its own resumption. Every while test reads the current binding.
A successful finite loop ends in a single false result. Observations
are checked against the log at the program point of the assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJobs
open Values

open Objects
open ModuleAsync (World Resumed resumed wait report checked pushResult push
  Accepted Delivered accepted_iff finished finish)

inductive Action : World → Operation → World → Prop where
  | push : Action s (.push v) (ModuleAsync.push s (.text v))
  | wait : Resumed s (.scalar d) (.fulfilled v) t → Action s (.suspend d) t
  | length : Resumed (pushResult s (.text label)).2 (pushResult s (.text label)).1
      (.fulfilled v) t → Action s (.waitLength label) t

inductive Actions : World → List Operation → World → Prop where
  | nil : Actions s [] s
  | cons : Action s x t → Actions t xs last → Actions s (x :: xs) last

theorem paused {s v t} (ok : pause s v = some t) :
    ∃ out, Resumed s v (.fulfilled out) t := by
  unfold pause at ok
  obtain ⟨⟨r,w⟩,ran,eq⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | rejected _ => contradiction
  | fulfilled out =>
    change some w = some t at eq
    cases eq
    exact ⟨out,resumed ran⟩

theorem acted {s op t} (ok : perform s op = some t) : Action s op t := by
  cases op with
  | push v =>
    cases ok
    exact .push
  | suspend d =>
    obtain ⟨_,h⟩ := paused (s := s) (v := .scalar d) ok
    exact .wait h
  | waitLength v =>
    obtain ⟨_,h⟩ := paused (s := (pushResult s (.text v)).2) (v := (pushResult s (.text v)).1) ok
    exact .length h

theorem actions {ops s t} (ok : body ops s = some t) : Actions s ops t := by
  induction ops generalizing s with
  | nil => cases ok; exact .nil
  | cons op rest ih =>
    obtain ⟨u,a,b⟩ := Assign.bind_some_iff.mp ok
    exact .cons (acted a) (ih b)

-- A condition records the actual promise identity returned by
-- resolution of the slot. This information is not supplied by the trace.
structure ReadAt (name : String) (s : World) (id : Nat) (v : Bool) (t : World) : Prop where
  bound : ModuleAwait.lookup name s.env = some (.promise id)
  reaction : Resumed s (.promise id) (.fulfilled (.scalar (.flag v))) t

theorem tested {name s id v t} (ok : test name s = some ((id,v),t)) :
    ReadAt name s id v t := by
  unfold test at ok
  obtain ⟨val,lookup,ok⟩ := Assign.bind_some_iff.mp ok
  cases val with
  | promise k =>
    obtain ⟨⟨r,u⟩,ran,eq⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | rejected _ => contradiction
    | fulfilled value =>
      cases value with
      | scalar d =>
        cases d with
        | flag flag =>
          change some ((k,flag),u) = some ((id,v),t) at eq
          cases eq
          exact ⟨lookup,resumed ran⟩
        | _ => contradiction
      | _ => contradiction
  | _ => contradiction

inductive Loop (name : String) : World → List Sample → World → Prop where
  | stop : ReadAt name s i false t → Loop name s [(i,false)] t
  | next : ReadAt name s i true u → Loop name u rest t → Loop name s ((i,true)::rest) t

theorem iterated {name n s trace t} (ok : repeatWhile name n s = some (trace,t)) :
    Loop name s trace t := by
  induction n generalizing s trace with
  | zero => contradiction
  | succ n ih =>
    rw [repeatWhile] at ok
    obtain ⟨⟨⟨id,value⟩,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases value with
    | false =>
      change some ([(id,false)],u) = some (trace,t) at rest
      cases rest
      exact .stop (tested ran)
    | true =>
      change (repeatWhile name n u >>= fun p => some ((id,true) :: p.1,p.2)) = some (trace,t) at rest
      obtain ⟨⟨xs,w⟩,sub,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact .next (tested ran) (ih sub)

theorem Loop.exits {name s trace t} (ok : Loop name s trace t) :
    ∃ (earlier : List Nat) (last : Nat), trace = earlier.map (fun id : Nat => (id,true)) ++ [(last,false)] := by
  induction ok with
  | stop _ => exact ⟨[],_,rfl⟩
  | @next _ id _ _ _ _ _ ih =>
    obtain ⟨xs,last,eq⟩ := ih
    subst_vars
    exact ⟨id :: xs,last,rfl⟩

theorem Loop.first {name s id v rest t} (ok : Loop name s ((id,v)::rest) t) :
    ModuleAwait.lookup name s.env = some (.promise id) := by
  cases ok with
  | stop h => exact h.bound
  | next h _ => exact h.bound

theorem observations {os s t} (ok : observe os s = some t) :
    os.all (matchesLog s.log) = true ∧ t.log = s.log ∧ t.reports = false :: s.reports := by
  induction os generalizing s with
  | nil => cases ok; exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [observe] at ok
    obtain ⟨_,allowed,next⟩ := Assign.bind_some_iff.mp ok
    have good : matchesLog s.log x = true := by
      cases yes : matchesLog s.log x with
      | true => rfl
      | false => rw [yes] at allowed; contradiction
    obtain ⟨all,log,signals⟩ := ih next
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨good,all⟩,log,signals⟩

end JsProof.Test262.ModuleJobs
