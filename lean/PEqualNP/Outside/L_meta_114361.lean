import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114361

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

def asg (a : Nat) (i : Fin 6) : Bool := a.testBit i.val


namespace Maj3LB

def mkBV8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
  BitVec.ofNat 8 (
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
    (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0))

def bv3 (f : (Fin 3 → Bool) → Bool) : BitVec 8 :=
  mkBV8 (f ![false, false, false]) (f ![true, false, false]) (f ![false, true, false]) (f ![true, true, false])
        (f ![false, false, true])  (f ![true, false, true])  (f ![false, true, true])  (f ![true, true, true])

lemma bv3_false : bv3 (fun _ => false) = 0#8 := by decide
lemma bv3_true : bv3 (fun _ => true) = 255#8 := by decide

lemma mkBV8_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 0 = b0 ∧
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 1 = b1 ∧
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 2 = b2 ∧
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 3 = b3 ∧
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 4 = b4 ∧
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 5 = b5 ∧
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 6 = b6 ∧
    (mkBV8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD 7 = b7 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

lemma bv3_ext {a b : BitVec 8}
    (h0 : a.getLsbD 0 = b.getLsbD 0) (h1 : a.getLsbD 1 = b.getLsbD 1)
    (h2 : a.getLsbD 2 = b.getLsbD 2) (h3 : a.getLsbD 3 = b.getLsbD 3)
    (h4 : a.getLsbD 4 = b.getLsbD 4) (h5 : a.getLsbD 5 = b.getLsbD 5)
    (h6 : a.getLsbD 6 = b.getLsbD 6) (h7 : a.getLsbD 7 = b.getLsbD 7) : a = b := by
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma bv3_not (f : (Fin 3 → Bool) → Bool) : bv3 (fun x => !(f x)) = ~~~(bv3 f) := by
  unfold bv3
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := mkBV8_getLsbD (!(f ![false, false, false])) (!(f ![true, false, false])) (!(f ![false, true, false])) (!(f ![true, true, false]))
    (!(f ![false, false, true])) (!(f ![true, false, true])) (!(f ![false, true, true])) (!(f ![true, true, true]))
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := mkBV8_getLsbD (f ![false, false, false]) (f ![true, false, false]) (f ![false, true, false]) (f ![true, true, false])
    (f ![false, false, true]) (f ![true, false, true]) (f ![false, true, true]) (f ![true, true, true])
  apply bv3_ext <;> simp only [BitVec.getLsbD_not, decide_eq_true_eq]
  · rw [a0, b0]; simp
  · rw [a1, b1]; simp
  · rw [a2, b2]; simp
  · rw [a3, b3]; simp
  · rw [a4, b4]; simp
  · rw [a5, b5]; simp
  · rw [a6, b6]; simp
  · rw [a7, b7]; simp

lemma bv3_and (f g : (Fin 3 → Bool) → Bool) : bv3 (fun x => f x && g x) = bv3 f &&& bv3 g := by
  unfold bv3
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩ := mkBV8_getLsbD (f ![false, false, false] && g ![false, false, false]) (f ![true, false, false] && g ![true, false, false])
    (f ![false, true, false] && g ![false, true, false]) (f ![true, true, false] && g ![true, true, false])
    (f ![false, false, true] && g ![false, false, true]) (f ![true, false, true] && g ![true, false, true])
    (f ![false, true, true] && g ![false, true, true]) (f ![true, true, true] && g ![true, true, true])
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := mkBV8_getLsbD (f ![false, false, false]) (f ![true, false, false]) (f ![false, true, false]) (f ![true, true, false])
    (f ![false, false, true]) (f ![true, false, true]) (f ![false, true, true]) (f ![true, true, true])
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := mkBV8_getLsbD (g ![false, false, false]) (g ![true, false, false]) (g ![false, true, false]) (g ![true, true, false])
    (g ![false, false, true]) (g ![true, false, true]) (g ![false, true, true]) (g ![true, true, true])
  apply bv3_ext <;> simp only [BitVec.getLsbD_and]
  · rw [c0, a0, b0]
  · rw [c1, a1, b1]
  · rw [c2, a2, b2]
  · rw [c3, a3, b3]
  · rw [c4, a4, b4]
  · rw [c5, a5, b5]
  · rw [c6, a6, b6]
  · rw [c7, a7, b7]

lemma bv3_or (f g : (Fin 3 → Bool) → Bool) : bv3 (fun x => f x || g x) = bv3 f ||| bv3 g := by
  unfold bv3
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩ := mkBV8_getLsbD (f ![false, false, false] || g ![false, false, false]) (f ![true, false, false] || g ![true, false, false])
    (f ![false, true, false] || g ![false, true, false]) (f ![true, true, false] || g ![true, true, false])
    (f ![false, false, true] || g ![false, false, true]) (f ![true, false, true] || g ![true, false, true])
    (f ![false, true, true] || g ![false, true, true]) (f ![true, true, true] || g ![true, true, true])
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := mkBV8_getLsbD (f ![false, false, false]) (f ![true, false, false]) (f ![false, true, false]) (f ![true, true, false])
    (f ![false, false, true]) (f ![true, false, true]) (f ![false, true, true]) (f ![true, true, true])
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := mkBV8_getLsbD (g ![false, false, false]) (g ![true, false, false]) (g ![false, true, false]) (g ![true, true, false])
    (g ![false, false, true]) (g ![true, false, true]) (g ![false, true, true]) (g ![true, true, true])
  apply bv3_ext <;> simp only [BitVec.getLsbD_or]
  · rw [c0, a0, b0]
  · rw [c1, a1, b1]
  · rw [c2, a2, b2]
  · rw [c3, a3, b3]
  · rw [c4, a4, b4]
  · rw [c5, a5, b5]
  · rw [c6, a6, b6]
  · rw [c7, a7, b7]

def stepBV (S : List (BitVec 8)) : List (BitVec 8) :=
  (S.map (~~~·) ++ S.flatMap (fun a => S.flatMap (fun b => [a &&& b, a ||| b]))).eraseDups.filter (fun v => decide (v ∉ S))

lemma mem_stepBV_not {S : List (BitVec 8)} {a : BitVec 8} (ha : a ∈ S) (hnot : ~~~a ∉ S) :
    ~~~a ∈ stepBV S := by
  simp only [stepBV, List.mem_filter, decide_eq_true_eq]
  exact ⟨List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)), hnot⟩

lemma mem_stepBV_and {S : List (BitVec 8)} {a b : BitVec 8} (ha : a ∈ S) (hb : b ∈ S) (hnot : a &&& b ∉ S) :
    a &&& b ∈ stepBV S := by
  simp only [stepBV, List.mem_filter, decide_eq_true_eq]
  refine ⟨List.mem_eraseDups.2 (List.mem_append_right _ ?_), hnot⟩
  exact List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, by simp⟩⟩

lemma mem_stepBV_or {S : List (BitVec 8)} {a b : BitVec 8} (ha : a ∈ S) (hb : b ∈ S) (hnot : a ||| b ∉ S) :
    a ||| b ∈ stepBV S := by
  simp only [stepBV, List.mem_filter, decide_eq_true_eq]
  refine ⟨List.mem_eraseDups.2 (List.mem_append_right _ ?_), hnot⟩
  exact List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, by simp⟩⟩

def noReach (target : BitVec 8) : ℕ → List (BitVec 8) → Bool
  | 0, S => decide (target ∉ S)
  | k + 1, S => noReach target k S && (stepBV S).all (fun v => noReach target k (v :: S))

lemma gate_step_mem (g : Gate) (hok : Ok g) (S : List (BitVec 8))
    (h0 : 0#8 ∈ S) (h1 : 255#8 ∈ S)
    (w : (Fin 3 → Bool) → List Bool)
    (hw : ∀ j, bv3 (fun x => (w x).getD j false) ∈ S) :
    let v := bv3 (fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false))
    v ∈ S ∨ v ∈ stepBV S := by
  obtain ⟨hop, hlen⟩ := hok
  rcases hop with hop | hop | hop
  · have hop : g.op = GateOp.and := hop
    rcases hgi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · left; simpa [hop, hgi, GateOp.eval, bv3_true] using h1
    · left; simpa [hop, hgi, GateOp.eval] using hw a
    · have heq : bv3 (fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)) =
          bv3 (fun x => (w x).getD a false) &&& bv3 (fun x => (w x).getD b false) := by
        simp only [hop, hgi, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        exact bv3_and _ _
      by_cases hmem : bv3 (fun x => (w x).getD a false) &&& bv3 (fun x => (w x).getD b false) ∈ S
      · left; rw [← hgi, heq]; exact hmem
      · right; rw [← hgi, heq]; exact mem_stepBV_and (hw a) (hw b) hmem
    · simp [hgi] at hlen
  · have hop : g.op = GateOp.or := hop
    rcases hgi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · left; simpa [hop, hgi, GateOp.eval, bv3_false] using h0
    · left; simpa [hop, hgi, GateOp.eval] using hw a
    · have heq : bv3 (fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)) =
          bv3 (fun x => (w x).getD a false) ||| bv3 (fun x => (w x).getD b false) := by
        simp only [hop, hgi, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        exact bv3_or _ _
      by_cases hmem : bv3 (fun x => (w x).getD a false) ||| bv3 (fun x => (w x).getD b false) ∈ S
      · left; rw [← hgi, heq]; exact hmem
      · right; rw [← hgi, heq]; exact mem_stepBV_or (hw a) (hw b) hmem
    · simp [hgi] at hlen
  · have hop : g.op = GateOp.not := hop
    rcases hgi : g.inputs with _ | ⟨a, tl⟩
    · left; simpa [hop, hgi, GateOp.eval, bv3_true] using h1
    · have heq : bv3 (fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)) =
          ~~~(bv3 (fun x => (w x).getD a false)) := by
        simp only [hop, hgi, List.map_cons, GateOp.eval, List.headD_cons]
        exact bv3_not _
      by_cases hmem : ~~~(bv3 (fun x => (w x).getD a false)) ∈ S
      · left; rw [← hgi, heq]; exact hmem
      · right; rw [← hgi, heq]; exact mem_stepBV_not (hw a) hmem

lemma noReach_sound (target : BitVec 8) (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) :
    ∀ (S : List (BitVec 8)) (w : (Fin 3 → Bool) → List Bool) (m : ℕ),
      (∀ x, (w x).length = m) →
      0#8 ∈ S → 255#8 ∈ S →
      (∀ j, bv3 (fun x => (w x).getD j false) ∈ S) →
      noReach target gs.length S = true →
      ∀ j, bv3 (fun x => (q3 gs (w x)).getD j false) ≠ target := by
  induction gs with
  | nil =>
    intro S w m _ _ _ hw hnr j heq
    have hnot : target ∉ S := by simpa [noReach] using hnr
    exact hnot (heq ▸ hw j)
  | cons g gs ih =>
    intro S w m hml h0 h1 hw hnr j
    simp only [List.length_cons, noReach, Bool.and_eq_true, List.all_eq_true] at hnr
    obtain ⟨hnr_same, hnr_step⟩ := hnr
    set w' : (Fin 3 → Bool) → List Bool := fun x => w x ++ [g.op.eval (g.inputs.map fun a => (w x).getD a false)]
    have hml' : ∀ x, (w' x).length = m + 1 := fun x => by simp [w', hml x]
    have hstep := gate_step_mem g (hok g List.mem_cons_self) S h0 h1 w hw
    rcases hstep with hin | hst
    · apply ih (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) S w' (m + 1) hml' h0 h1 ?_ hnr_same j
      intro k
      by_cases hkm : k = m
      · rw [hkm]
        have : (fun x => (w' x).getD m false) = (fun x => g.op.eval (g.inputs.map fun a => (w x).getD a false)) := by
          funext x; exact z2 (w x) _ false m (hml x)
        rw [this]; exact hin
      · have : (fun x => (w' x).getD k false) = (fun x => (w x).getD k false) := by
          funext x; exact q8 (w x) _ false k (by rw [hml x]; exact hkm)
        rw [this]; exact hw k
    · set v := bv3 (fun x => g.op.eval (g.inputs.map fun a => (w x).getD a false))
      apply ih (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) (v :: S) w' (m + 1) hml'
        (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h1) ?_ (hnr_step v hst) j
      intro k
      by_cases hkm : k = m
      · rw [hkm]
        have : (fun x => (w' x).getD m false) = (fun x => g.op.eval (g.inputs.map fun a => (w x).getD a false)) := by
          funext x; exact z2 (w x) _ false m (hml x)
        rw [this]; exact List.mem_cons_self
      · have : (fun x => (w' x).getD k false) = (fun x => (w x).getD k false) := by
          funext x; exact q8 (w x) _ false k (by rw [hml x]; exact hkm)
        rw [this]; exact List.mem_cons_of_mem _ (hw k)

lemma noReach_mono (target : BitVec 8) : ∀ (k k' : ℕ) (S : List (BitVec 8)),
    k ≤ k' → noReach target k' S = true → noReach target k S = true := by
  intro k k' S hle h
  induction hle with
  | refl => exact h
  | step _ ih =>
    simp only [noReach, Bool.and_eq_true] at h
    exact ih h.1

lemma noReach_maj3_3 : noReach (232#8) 3 [0#8, 255#8, 170#8, 204#8, 240#8] = true := by
  decide +kernel

theorem maj3_lb (t : ℕ) (h : HasCircuitSize 3 (fun x : Fin 3 → Bool => (232 : ℕ).testBit (tableIndex x)) t) : 4 ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hle3 : C.gates.length ≤ 3 := by
    have : C.gates.length = C.size := rfl
    omega
  have hnr : noReach (232#8) C.gates.length [0#8, 255#8, 170#8, 204#8, 240#8] = true :=
    noReach_mono 232#8 C.gates.length 3 _ hle3 noReach_maj3_3
  have hw0 : ∀ j, bv3 (fun x : Fin 3 → Bool => (List.ofFn x).getD j false) ∈ ([0#8, 255#8, 170#8, 204#8, 240#8] : List (BitVec 8)) := by
    intro j
    by_cases hj : j < 3
    · have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjc with rfl | rfl | rfl
      · have : bv3 (fun x : Fin 3 → Bool => (List.ofFn x).getD 0 false) = 170#8 := by decide
        rw [this]; simp
      · have : bv3 (fun x : Fin 3 → Bool => (List.ofFn x).getD 1 false) = 204#8 := by decide
        rw [this]; simp
      · have : bv3 (fun x : Fin 3 → Bool => (List.ofFn x).getD 2 false) = 240#8 := by decide
        rw [this]; simp
    · have : (fun x : Fin 3 → Bool => (List.ofFn x).getD j false) = (fun _ => false) := by
        funext x; exact lGD (List.ofFn x) false (by simp; omega)
      rw [this, bv3_false]; simp
  have hne := noReach_sound 232#8 C.gates hfan [0#8, 255#8, 170#8, 204#8, 240#8] (fun x => List.ofFn x) 3
    (fun _ => by simp) (by simp) (by simp) hw0 hnr C.output
  apply hne
  have heq : (fun x : Fin 3 → Bool => (q3 C.gates (List.ofFn x)).getD C.output false) =
      (fun x : Fin 3 → Bool => (232 : ℕ).testBit (tableIndex x)) := by
    funext x; exact hev x
  rw [heq]
  decide

end Maj3LB

lemma lower4 (t : ℕ) (h : HasCircuitSize 4 (fun x : Fin 4 → Bool => (43136 : ℕ).testBit (tableIndex x)) t) : 5 ≤ t := by
  obtain ⟨s1, hs1, r1⟩ := q70 3 (fun x : Fin 4 → Bool => (43136 : ℕ).testBit (tableIndex x)) 0 true t
    ⟨fun i => (15 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (15 : ℕ).testBit i.val, by decide⟩ h
  have m := yn (![0, 0, 1, 2] : Fin 4 → Fin 3) _ s1 r1
  have e : (fun x : Fin 3 → Bool => (fun x : Fin 4 → Bool => (43136 : ℕ).testBit (tableIndex x)) (Function.update (x ∘ (![0, 0, 1, 2] : Fin 4 → Fin 3)) 0 true)) =
      (fun x : Fin 3 → Bool => (232 : ℕ).testBit (tableIndex x)) := by
    funext x
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx]
    have h3 : ∀ a b c : Bool, (43136 : ℕ).testBit (tableIndex (Function.update (![a, b, c] ∘ (![0, 0, 1, 2] : Fin 4 → Fin 3)) 0 true)) =
        (232 : ℕ).testBit (tableIndex ![a, b, c]) := by decide
    exact h3 (x 0) (x 1) (x 2)
  rw [e] at m
  have hl := Maj3LB.maj3_lb s1 m
  omega

theorem lowerAll (t : ℕ) (h : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) t) : 7 ≤ t := by
  obtain ⟨s1, hs1, r1⟩ := q70 5 (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) 0 true t
    ⟨asg 2, by decide +kernel⟩ ⟨asg 0, asg 2, by decide +kernel⟩ h
  obtain ⟨s2, hs2, r2⟩ := q70 5 (fun x : Fin 6 → Bool => (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) (Function.update x 0 true)) 1 false s1
    ⟨asg 0, by decide +kernel⟩ ⟨asg 0, asg 28, by decide +kernel⟩ r1
  have m := yn (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4) _ s2 r2
  have e : (fun x : Fin 4 → Bool => (fun x : Fin 6 → Bool => (fun x : Fin 6 → Bool => (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) (Function.update x 0 true)) (Function.update x 1 false)) (x ∘ (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4))) = (fun x : Fin 4 → Bool => (43136 : ℕ).testBit (tableIndex x)) := by decide +kernel
  rw [e] at m
  have hl := lower4 s2 m
  omega
namespace Dual

def dualGate (len : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.all (fun i => decide (i < len)) then ⟨.or, g.inputs⟩ else ⟨.and, []⟩
  | .or  => ⟨.and, g.inputs.filter (fun i => decide (i < len))⟩
  | .not => match g.inputs with
            | i :: _ => if i < len then ⟨.not, [i]⟩ else ⟨.or, []⟩
            | []     => ⟨.or, []⟩
  | _    => g

lemma dualGate_ok (len : ℕ) (g : Gate) (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGate len g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (dualGate len g).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := g
  rcases h with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · unfold dualGate
    split_ifs <;> simp [hlen]
  · unfold dualGate
    exact ⟨Or.inl rfl, (List.length_filter_le _ _).trans hlen⟩
  · unfold dualGate
    cases ins with
    | nil => simp
    | cons i rest =>
      by_cases hi : i < len <;> simp [hi]

lemma dualGate_eval (w : List Bool) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (dualGate w.length g).op.eval ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
      !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have hget : ∀ i, i < w.length → (w.map (!·)).getD i false = !(w.getD i false) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi]
    simp
  have hge : ∀ i, ¬(i < w.length) → w.getD i false = false := by
    intro i hi
    exact List.getD_eq_default _ _ (by omega)
  rcases hop with rfl | rfl | rfl
  · unfold dualGate
    by_cases hall : ins.all (fun i => decide (i < w.length)) = true
    · rw [if_pos hall]
      simp only [GateOp.eval, List.any_map, List.all_map]
      induction ins with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        simp only [List.any_cons, List.all_cons, Function.comp_apply, id_eq, hget a hall.1, ih hall.2, Bool.not_and]
    · rw [if_neg hall]
      simp only [GateOp.eval, List.all_nil]
      have hex : ∃ a ∈ ins, ¬(a < w.length) := by
        by_contra hno
        push_neg at hno
        apply hall
        rw [List.all_eq_true]
        intro a ha
        exact decide_eq_true (hno a ha)
      obtain ⟨a, ha, hna⟩ := hex
      have hfalse : (ins.map fun i => w.getD i false).all id = false := by
        rw [List.all_eq_false]
        refine ⟨false, List.mem_map.2 ⟨a, ha, hge a hna⟩, by decide⟩
      rw [hfalse]
      rfl
  · unfold dualGate
    simp only [GateOp.eval, List.all_map, List.any_map]
    induction ins with
    | nil => rfl
    | cons a tl ih =>
      by_cases ha : a < w.length
      · simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.all_cons, List.any_cons,
          Function.comp_apply, id_eq, hget a ha, ih, Bool.not_or]
      · simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, List.any_cons,
          Function.comp_apply, id_eq, hge a ha, Bool.false_or, ih]
  · unfold dualGate
    cases ins with
    | nil => simp [GateOp.eval]
    | cons a tl =>
      by_cases ha : a < w.length
      · simp [ha, GateOp.eval, hget a ha]
      · simp [ha, GateOp.eval, hge a ha]

def dualGates : ℕ → List Gate → List Gate
  | _, [] => []
  | len, g :: gs => dualGate len g :: dualGates (len + 1) gs

lemma dualGates_len (len : ℕ) (gs : List Gate) : (dualGates len gs).length = gs.length := by
  induction gs generalizing len with
  | nil => rfl
  | cons g gs ih => simp [dualGates, ih]

lemma dualGates_ok (len : ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGates len gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing len with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_ok len g (h g (by simp))
    · exact ih (len + 1) (fun x hx => h x (by simp [hx])) g' hg'

lemma dualGates_wires (gs : List Gate) (w : List Bool)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    q3 (dualGates w.length gs) (w.map (!·)) = (q3 gs w).map (!·) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [dualGates, q3, List.foldl_cons]
    have hstep := dualGate_eval w g (h g (by simp))
    have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by simp
    have hmap : (w.map (!·)) ++ [(dualGate w.length g).op.eval ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false)] =
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).map (!·) := by
      rw [hstep, List.map_append]; rfl
    rw [hmap, ← hlen]
    exact ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (fun x hx => h x (by simp [hx]))

lemma hasCircuitSize_dual {n : ℕ} (f : BFn n) (s : ℕ)
    (hne : ∃ x : Fin n → Bool, f x = true)
    (h : HasCircuitSize n f s) :
    HasCircuitSize n (fun x => !(f (fun i => !x i))) s := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hout : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x0, hx0⟩ := hne
    have hlen : (C.wires (List.ofFn x0)).length = n + C.gates.length := by
      have := qu C.gates (List.ofFn x0)
      simpa [Circuit.wires, q3] using this
    have hfls : C.eval (List.ofFn x0) = false := by
      unfold Circuit.eval
      exact List.getD_eq_default _ _ (by omega)
    rw [hev x0] at hfls
    rw [hx0] at hfls
    exact Bool.noConfusion hfls
  let C' : Circuit := ⟨dualGates n C.gates, C.output⟩
  refine ⟨C', ?_, ?_, ?_⟩
  · exact dualGates_ok n C.gates hfan
  · simpa [C', Circuit.size, dualGates_len] using hsz
  · intro x
    have hof : List.ofFn x = (List.ofFn (fun i => !x i)).map (!·) := by
      simp [List.map_ofFn, Function.comp_def]
    have hlen0 : (List.ofFn (fun i : Fin n => !x i)).length = n := by simp
    have hw : C'.wires (List.ofFn x) = (C.wires (List.ofFn (fun i => !x i))).map (!·) := by
      have := dualGates_wires C.gates (List.ofFn (fun i => !x i)) (fun g hg => (hfan g hg).1)
      rw [hlen0, ← hof] at this
      exact this
    have hlenC : (C.wires (List.ofFn (fun i => !x i))).length = n + C.gates.length := by
      have := qu C.gates (List.ofFn (fun i => !x i))
      simpa [Circuit.wires, q3] using this
    show (C'.wires (List.ofFn x)).getD C.output false = !(f (fun i => !x i))
    rw [hw, List.getD_eq_getElem _ _ (by simp [hlenC, hout]), List.getElem_map]
    have hgetC : (C.wires (List.ofFn (fun i => !x i)))[C.output]'(by omega) = C.eval (List.ofFn (fun i => !x i)) := by
      unfold Circuit.eval
      exact (List.getD_eq_getElem _ _ (by omega)).symm
    rw [hgetC, hev (fun i => !x i)]

end Dual


abbrev T114361 : ℕ := 312082572387519423183511229417299962560

def fTarget (x : Fin 7 → Bool) : Bool :=
  Nat.testBit T114361 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

def asg7 (a : ℕ) (i : Fin 7) : Bool := a.testBit i.val

lemma vec7 (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i; fin_cases i <;> rfl

lemma eq7 {f g : BFn 7}
    (h : ∀ a b c d e u v : Bool, f ![a, b, c, d, e, u, v] = g ![a, b, c, d, e, u, v]) : f = g := by
  funext x; rw [vec7 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

lemma vec6 (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i; fin_cases i <;> rfl

lemma eq6 {f g : BFn 6}
    (h : ∀ a b c d e u : Bool, f ![a, b, c, d, e, u] = g ![a, b, c, d, e, u]) : f = g := by
  funext x; rw [vec6 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

lemma getD_ofFn7 {α : Type} (f : Fin 7 → α) (d : α) (k : ℕ) (hk : k < 7) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

lemma lb_x0_1 (t : ℕ) (h : HasCircuitSize 7 (fun x => fTarget (Function.update x 0 true)) t) : 7 ≤ t := by
  let r : Fin 7 → Fin 6 := ![0, 1, 2, 0, 3, 4, 5]
  have m := yn r (fun x => fTarget (Function.update x 0 true)) t h
  have hne : ∃ x : Fin 6 → Bool, fTarget (Function.update (x ∘ r) 0 true) = true :=
    ⟨fun _ => true, by decide⟩
  have hd := Dual.hasCircuitSize_dual (fun x : Fin 6 → Bool => fTarget (Function.update (x ∘ r) 0 true)) t hne m
  have heq : (fun x : Fin 6 → Bool => !(fTarget (Function.update ((fun i => !x i) ∘ r) 0 true))) =
      (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) :=
    eq6 (by decide)
  rw [heq] at hd
  exact lowerAll t hd

lemma lb_x1_1 (t : ℕ) (h : HasCircuitSize 7 (fun x => fTarget (Function.update x 1 true)) t) : 7 ≤ t := by
  let r : Fin 7 → Fin 6 := ![1, 0, 0, 2, 3, 4, 5]
  have m := yn r (fun x => fTarget (Function.update x 1 true)) t h
  have hne : ∃ x : Fin 6 → Bool, fTarget (Function.update (x ∘ r) 1 true) = true :=
    ⟨fun _ => true, by decide⟩
  have hd := Dual.hasCircuitSize_dual (fun x : Fin 6 → Bool => fTarget (Function.update (x ∘ r) 1 true)) t hne m
  have heq : (fun x : Fin 6 → Bool => !(fTarget (Function.update ((fun i => !x i) ∘ r) 1 true))) =
      (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) :=
    eq6 (by decide)
  rw [heq] at hd
  exact lowerAll t hd

lemma lb_x2_0 (t : ℕ) (h : HasCircuitSize 7 (fun x => fTarget (Function.update x 2 false)) t) : 7 ≤ t := by
  let r : Fin 7 → Fin 6 := ![0, 2, 0, 1, 3, 4, 5]
  have m := yn r (fun x => fTarget (Function.update x 2 false)) t h
  have heq : (fun x : Fin 6 → Bool => fTarget (Function.update (x ∘ r) 2 false)) =
      (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) :=
    eq6 (by decide)
  rw [heq] at m
  exact lowerAll t m

lemma lb_x3_0 (t : ℕ) (h : HasCircuitSize 7 (fun x => fTarget (Function.update x 3 false)) t) : 7 ≤ t := by
  let r : Fin 7 → Fin 6 := ![2, 0, 1, 0, 3, 4, 5]
  have m := yn r (fun x => fTarget (Function.update x 3 false)) t h
  have heq : (fun x : Fin 6 → Bool => fTarget (Function.update (x ∘ r) 3 false)) =
      (fun x : Fin 6 → Bool => (12153148899355822216 : ℕ).testBit (tableIndex x)) :=
    eq6 (by decide)
  rw [heq] at m
  exact lowerAll t m

def initFix (i : Fin 7) (b : Bool) : List Stat :=
  List.ofFn (fun j : Fin 7 => if j = i then Sum.inl b else Sum.inr (j : ℕ))

lemma initFix_len (i : Fin 7) (b : Bool) : (initFix i b).length = 7 := by
  simp only [initFix, List.length_ofFn]

lemma initFix_getD_self (i : Fin 7) (b : Bool) :
    (initFix i b).getD (i : ℕ) (Sum.inl false) = Sum.inl b := by
  unfold initFix
  rw [getD_ofFn7 _ _ (i : ℕ) i.isLt]
  simp only [Fin.eta, ↓reduceIte]

lemma inv_initFix (i : Fin 7) (b : Bool) (x : Fin 7 → Bool) :
    Inv 7 (List.ofFn x) (List.ofFn (Function.update x i b)) (initFix i b, []) := by
  refine ⟨by simp only [initFix, List.length_ofFn], ?_⟩
  intro k
  by_cases hk : k < 7
  · unfold initFix
    rw [getD_ofFn7 _ _ k hk, getD_ofFn7 _ _ k hk]
    simp only [List.length_nil, add_zero]
    by_cases hki : (⟨k, hk⟩ : Fin 7) = i
    · rw [if_pos hki, hki, fUS]; exact ⟨trivial, rfl⟩
    · rw [if_neg hki, fUN hki]
      refine ⟨hk, ?_⟩
      show (List.ofFn x).getD k false = x ⟨k, hk⟩
      exact getD_ofFn7 x false k hk
  · rw [lGD _ _ (by rw [initFix_len]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
    exact ⟨trivial, rfl⟩

lemma q3_agree_outside (S : ℕ → Prop) (gs : List Gate)
    (hno : ∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ S a) :
    ∀ w1 w2 : List Bool, w1.length = w2.length →
      (∀ k, ¬ S k → w1.getD k false = w2.getD k false) →
      ∀ k, ¬ S k → (q3 gs w1).getD k false = (q3 gs w2).getD k false := by
  induction gs with
  | nil => intro w1 w2 _ hag k hk; exact hag k hk
  | cons g gs ih =>
    intro w1 w2 hlen hag k hk
    have hval : g.op.eval (g.inputs.map fun a => w1.getD a false) =
        g.op.eval (g.inputs.map fun a => w2.getD a false) := by
      congr 1
      apply List.map_congr_left
      intro a ha
      exact hag a (hno g List.mem_cons_self a ha)
    apply ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
      (w1 ++ [g.op.eval (g.inputs.map fun a => w1.getD a false)])
      (w2 ++ [g.op.eval (g.inputs.map fun a => w2.getD a false)])
      (by simp [hlen])
    · intro j hj
      by_cases hjl : j = w1.length
      · subst hjl; rw [z0, hlen, z0, hval]
      · rw [q8 _ _ _ _ hjl, q8 _ _ _ _ (by omega)]; exact hag j hj
    · exact hk

lemma q3_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (q3 gs w).getD k false = w.getD k false := by
  obtain ⟨t, ht, _⟩ := y1 gs w
  rw [ht]
  exact List.getD_append _ _ _ _ hk

lemma qa_len_of_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate)
    (h : (qg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none) :
    (qa n acc g).2.length = acc.2.length := by
  show (acc.2 ++ (qg g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [h]; simp

lemma unique_gate (gs : List Gate) (hout : ℕ)
    (hnok : ∀ g ∈ gs, NOk g)
    (hlen : gs.length ≤ 8)
    (hev : ∀ x : Fin 7 → Bool, (q3 gs (List.ofFn x)).getD hout false = fTarget x)
    (i : Fin 7) (b : Bool)
    (hdep : ∃ x : Fin 7 → Bool, fTarget (Function.update x i (!x i)) ≠ fTarget x)
    (hnc : ∃ x y : Fin 7 → Bool, fTarget (Function.update x i b) ≠ fTarget (Function.update y i b))
    (hlb : ∀ t : ℕ, HasCircuitSize 7 (fun x => fTarget (Function.update x i b)) t → 7 ≤ t) :
    gs.length = 8 ∧
    ∃ p : ℕ, ∃ hp : p < gs.length, ∃ u : ℕ,
      u < 7 + p ∧ u ≠ (i : ℕ) ∧
      (gs[p]'hp).op = (if b then GateOp.and else GateOp.or) ∧
      ((gs[p]'hp).inputs = [(i : ℕ), u] ∨ (gs[p]'hp).inputs = [u, (i : ℕ)]) ∧
      (∀ q : ℕ, (hq : q < gs.length) → q ≠ p → (i : ℕ) ∉ (gs[q]'hq).inputs) := by
  set acc := elim 7 gs (initFix i b, []) with hacc
  have hinv : ∀ x : Fin 7 → Bool,
      Inv 7 (List.ofFn x) (q3 gs (List.ofFn (Function.update x i b))) acc := by
    intro x
    exact j7 7 _ (by simp only [List.length_ofFn]) gs _ _ (fun g hg => (hnok g hg).1) (inv_initFix i b x)
  have hval : ∀ x : Fin 7 → Bool,
      ze (q3 acc.2 (List.ofFn x)) (acc.1.getD hout (Sum.inl false)) = fTarget (Function.update x i b) := by
    intro x
    rw [((hinv x).2 hout).2, hev]
  have hnot_const : ∀ c : Bool, acc.1.getD hout (Sum.inl false) ≠ Sum.inl c := by
    intro c hc
    obtain ⟨x, y, hne⟩ := hnc
    apply hne
    rw [← hval x, ← hval y, hc]; rfl
  have hge7 : 7 ≤ acc.2.length := by
    cases hst : acc.1.getD hout (Sum.inl false) with
    | inl c => exact absurd hst (hnot_const c)
    | inr j =>
      apply hlb acc.2.length
      refine ⟨⟨acc.2, j⟩, q156 7 gs _ (by simp), le_refl _, ?_⟩
      intro x
      have := hval x; rw [hst] at this; exact this
  have hout_ne_i : hout ≠ (i : ℕ) := by
    intro heq
    have h1 : acc.1.getD (i : ℕ) (Sum.inl false) = Sum.inl b := by
      rw [hacc, wy 7 (i : ℕ) _ gs _ (by rw [initFix_len]; exact i.isLt)]
      exact initFix_getD_self i b
    exact hnot_const b (heq ▸ h1)
  have hex_read : ∃ p : ℕ, ∃ hp : p < gs.length, (i : ℕ) ∈ (gs[p]'hp).inputs := by
    by_contra hno
    have hno' : ∀ g ∈ gs, (i : ℕ) ∉ g.inputs := by
      intro g hg hin
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg
      exact hno ⟨p, hp, hin⟩
    obtain ⟨x, hx⟩ := hdep
    apply hx
    rw [← hev, ← hev]
    apply q3_agree_outside (fun k => k = (i : ℕ)) gs
      (fun g hg a ha heq => hno' g hg (heq ▸ ha))
      (List.ofFn (Function.update x i (!x i))) (List.ofFn x) (by simp only [List.length_ofFn])
    · intro k hk
      by_cases hk7 : k < 7
      · rw [getD_ofFn7 _ _ k hk7, getD_ofFn7 _ _ k hk7]
        have hne : (⟨k, hk7⟩ : Fin 7) ≠ i := fun e => hk (congrArg Fin.val e)
        exact fUN hne
      · rw [lGD _ _ (by rw [List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
    · exact hout_ne_i
  classical
  have hex_nat : ∃ p : ℕ, ∃ hp : p < gs.length, (i : ℕ) ∈ (gs[p]'hp).inputs := hex_read
  let p := Nat.find hex_nat
  have hp_spec : ∃ hp : p < gs.length, (i : ℕ) ∈ (gs[p]'hp).inputs := Nat.find_spec hex_nat
  obtain ⟨hp, hmem_p⟩ := hp_spec
  have hp_min : ∀ q : ℕ, q < p → ∀ hq : q < gs.length, (i : ℕ) ∉ (gs[q]'hq).inputs := by
    intro q hqp hq hin
    exact Nat.find_min hex_nat hqp ⟨hq, hin⟩
  set pre := gs.take p with hpre_def
  set g := gs[p]'hp with hg_def
  set post := gs.drop (p + 1) with hpost_def
  have hsplit : gs = pre ++ g :: post := by
    have h1 := List.take_append_drop p gs
    have h2 : gs.drop p = g :: gs.drop (p + 1) := List.drop_eq_getElem_cons hp
    rw [h2] at h1
    exact h1.symm
  have hpre_len : pre.length = p := by simp [pre, Nat.le_of_lt hp]
  have hpost_len : post.length = gs.length - (p + 1) := by simp [post]
  set acc1 := elim 7 pre (initFix i b, []) with hacc1
  have hacc1_len : acc1.1.length = 7 + p := by
    rw [hacc1, q50, initFix_len, hpre_len]
  have hacc1_2_le : acc1.2.length ≤ p := by
    have h := q29 7 pre (initFix i b, [])
    rw [← hacc1, List.length_nil, zero_add, hpre_len] at h
    exact h
  have hacc1_i : acc1.1.getD (i : ℕ) (Sum.inl false) = Sum.inl b := by
    rw [hacc1, wy 7 (i : ℕ) _ pre _ (by rw [initFix_len]; exact i.isLt)]
    exact initFix_getD_self i b
  have hnok_g : NOk g := hnok g (by rw [hsplit]; simp)
  have hnok_post : ∀ g' ∈ post, NOk g' := fun g' hg' => hnok g' (by rw [hsplit]; simp [hg'])
  set ins := g.inputs.map (fun a => acc1.1.getD a (Sum.inl false)) with hins
  have hg_none : (qg g.op (7 + acc1.2.length) ins).1 = none := by
    apply jh
    · exact hnok_g.1.1
    · simpa [ins] using hnok_g.1.2
    · intro h; simpa [ins] using hnok_g.2 h
    · exact ⟨b, List.mem_map.2 ⟨(i : ℕ), hmem_p, hacc1_i⟩⟩
  set acc2 := qa 7 acc1 g with hacc2
  have hacc2_2_eq : acc2.2.length = acc1.2.length := qa_len_of_none 7 acc1 g hg_none
  have hacc_eq : acc = elim 7 post acc2 := by
    rw [hacc, hsplit, jz, k4]
  have hacc_le : acc.2.length ≤ acc2.2.length + post.length := by
    rw [hacc_eq]; exact q29 7 post acc2
  have hgs8 : gs.length = 8 := by omega
  have hpost_no_i : ∀ g' ∈ post, (i : ℕ) ∉ g'.inputs := by
    intro g' hg' hin
    have hacc2_i : acc2.1.getD (i : ℕ) (Sum.inl false) = Sum.inl b := by
      simp only [acc2, qa]
      rw [q8 _ _ _ _ (by rw [hacc1_len]; omega)]
      exact hacc1_i
    have hzt := zt 7 (i : ℕ) post acc2 hnok_post (by simp [acc2, qa, hacc1_len]; omega)
      ⟨b, hacc2_i⟩ ⟨g', hg', hin⟩
    rw [← hacc_eq] at hzt
    omega
  have huniq : ∀ q : ℕ, (hq : q < gs.length) → q ≠ p → (i : ℕ) ∉ (gs[q]'hq).inputs := by
    intro q hq hqp
    rcases lt_or_gt_of_ne hqp with hlt | hgt
    · exact hp_min q hlt hq
    · have hmem : gs[q]'hq ∈ post := by
        have hidx : q - (p + 1) < post.length := by rw [hpost_len]; omega
        have heq : post[q - (p + 1)]'hidx = gs[q]'hq := by
          simp only [post, List.getElem_drop]
          congr 1; omega
        rw [← heq]
        exact List.getElem_mem hidx
      exact hpost_no_i _ hmem
  set r2 := (qg g.op (7 + acc1.2.length) ins).2 with hr2
  have hr2_not_inl : ∀ c : Bool, r2 ≠ Sum.inl c := by
    intro c hc
    have hacc2_p : acc2.1.getD (7 + p) (Sum.inl false) = Sum.inl c := by
      simp only [acc2, qa]
      rw [z2 _ _ _ _ hacc1_len]
      exact hc
    by_cases hread_p : ∃ g' ∈ post, (7 + p) ∈ g'.inputs
    · have hzt := zt 7 (7 + p) post acc2 hnok_post
        (by simp [acc2, qa, hacc1_len]) ⟨c, hacc2_p⟩ hread_p
      rw [← hacc_eq] at hzt
      omega
    · push Not at hread_p
      by_cases hout_p : hout = 7 + p
      · have hconst : acc.1.getD hout (Sum.inl false) = Sum.inl c := by
          rw [hout_p, hacc_eq, wy 7 (7 + p) _ post acc2 (by simp [acc2, qa, hacc1_len])]
          exact hacc2_p
        exact hnot_const c hconst
      · obtain ⟨x, hx⟩ := hdep
        apply hx
        rw [← hev, ← hev]
        set w1 := q3 pre (List.ofFn (Function.update x i (!x i)))
        set w2 := q3 pre (List.ofFn x)
        have hw1_len : w1.length = 7 + p := by simp only [w1, qu, List.length_ofFn, hpre_len]
        have hw2_len : w2.length = 7 + p := by simp only [w2, qu, List.length_ofFn, hpre_len]
        have hpre_no_i : ∀ g' ∈ pre, ∀ a ∈ g'.inputs, a ≠ (i : ℕ) := by
          intro g' hg' a ha heq
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
          have hqp : q < p := by omega
          have hqgs : q < gs.length := by omega
          have heq_g : pre[q]'hq = gs[q]'hqgs := by simp [pre]
          rw [heq_g] at ha
          exact hp_min q hqp hqgs (heq ▸ ha)
        have hpre_ag : ∀ k, k ≠ (i : ℕ) → w1.getD k false = w2.getD k false := by
          apply q3_agree_outside (fun k => k = (i : ℕ)) pre hpre_no_i
            (List.ofFn (Function.update x i (!x i))) (List.ofFn x) (by simp only [List.length_ofFn])
          intro k hk
          by_cases hk7 : k < 7
          · rw [getD_ofFn7 _ _ k hk7, getD_ofFn7 _ _ k hk7]
            have hne : (⟨k, hk7⟩ : Fin 7) ≠ i := fun e => hk (congrArg Fin.val e)
            exact fUN hne
          · rw [lGD _ _ (by rw [List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
        set w1' := w1 ++ [g.op.eval (g.inputs.map fun a => w1.getD a false)]
        set w2' := w2 ++ [g.op.eval (g.inputs.map fun a => w2.getD a false)]
        have hw'_ag : ∀ k, ¬ (k = (i : ℕ) ∨ k = 7 + p) → w1'.getD k false = w2'.getD k false := by
          intro k hk
          push Not at hk
          rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]
          exact hpre_ag k hk.1
        have hpost_ag : ∀ k, ¬ (k = (i : ℕ) ∨ k = 7 + p) →
            (q3 post w1').getD k false = (q3 post w2').getD k false := by
          apply q3_agree_outside (fun k => k = (i : ℕ) ∨ k = 7 + p) post
            (fun g' hg' a ha hbad => by
              rcases hbad with rfl | rfl
              · exact hpost_no_i g' hg' ha
              · exact hread_p g' hg' ha)
            w1' w2' (by simp [w1', w2', hw1_len, hw2_len]) hw'_ag
        have hq1 : q3 gs (List.ofFn (Function.update x i (!x i))) = q3 post w1' := by
          rw [hsplit, zd]; rfl
        have hq2 : q3 gs (List.ofFn x) = q3 post w2' := by
          rw [hsplit, zd]; rfl
        rw [hq1, hq2]
        exact hpost_ag hout (by tauto)
  have hgop := hnok_g.1.1
  have hglen := hnok_g.1.2
  have hgnot := hnok_g.2
  have hex_u : g.op = (if b then GateOp.and else GateOp.or) ∧
      ∃ u : ℕ, u < 7 + p ∧ u ≠ (i : ℕ) ∧ (g.inputs = [(i : ℕ), u] ∨ g.inputs = [u, (i : ℕ)]) := by
    rcases hgop with hop | hop | hop
    · have hop' : g.op = GateOp.and := hop
      rcases hgi : g.inputs with _ | ⟨a, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩
      · simp [hgi] at hmem_p
      · simp [hgi] at hmem_p
        subst a
        have : r2 = Sum.inl b := by
          rw [hr2, hop', hins, hgi, List.map_cons, List.map_nil, hacc1_i]; rfl
        exact absurd this (hr2_not_inl b)
      · simp only [hgi, List.mem_cons, List.not_mem_nil, or_false] at hmem_p
        rcases hmem_p with hia | hic
        · subst hia
          cases hc_st : acc1.1.getD c (Sum.inl false) with
          | inl cb =>
            have : r2 = Sum.inl (b && cb) := by
              rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, hacc1_i, hc_st]; rfl
            exact absurd this (hr2_not_inl _)
          | inr cw =>
            cases b with
            | false =>
              have : r2 = Sum.inl false := by
                rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, hacc1_i, hc_st]; rfl
              exact absurd this (hr2_not_inl false)
            | true =>
              have hc_lt : c < 7 + p := by
                by_contra hge
                rw [lGD _ _ (by rw [hacc1_len]; omega)] at hc_st
                cases hc_st
              have hc_ne : c ≠ (i : ℕ) := by
                intro heq; subst heq; rw [hacc1_i] at hc_st; cases hc_st
              exact ⟨by simp [hop'], c, hc_lt, hc_ne, Or.inl rfl⟩
        · subst hic
          cases ha_st : acc1.1.getD a (Sum.inl false) with
          | inl ab =>
            have : r2 = Sum.inl (ab && b) := by
              rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, ha_st, hacc1_i]; rfl
            exact absurd this (hr2_not_inl _)
          | inr aw =>
            cases b with
            | false =>
              have : r2 = Sum.inl false := by
                rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, ha_st, hacc1_i]; rfl
              exact absurd this (hr2_not_inl false)
            | true =>
              have ha_lt : a < 7 + p := by
                by_contra hge
                rw [lGD _ _ (by rw [hacc1_len]; omega)] at ha_st
                cases ha_st
              have ha_ne : a ≠ (i : ℕ) := by
                intro heq; subst heq; rw [hacc1_i] at ha_st; cases ha_st
              exact ⟨by simp [hop'], a, ha_lt, ha_ne, Or.inr rfl⟩
      · simp [hgi] at hglen
    · have hop' : g.op = GateOp.or := hop
      rcases hgi : g.inputs with _ | ⟨a, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩
      · simp [hgi] at hmem_p
      · simp [hgi] at hmem_p
        subst a
        have : r2 = Sum.inl b := by
          rw [hr2, hop', hins, hgi, List.map_cons, List.map_nil, hacc1_i]; rfl
        exact absurd this (hr2_not_inl b)
      · simp only [hgi, List.mem_cons, List.not_mem_nil, or_false] at hmem_p
        rcases hmem_p with hia | hic
        · subst hia
          cases hc_st : acc1.1.getD c (Sum.inl false) with
          | inl cb =>
            have : r2 = Sum.inl (b || cb) := by
              rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, hacc1_i, hc_st]; rfl
            exact absurd this (hr2_not_inl _)
          | inr cw =>
            cases b with
            | true =>
              have : r2 = Sum.inl true := by
                rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, hacc1_i, hc_st]; rfl
              exact absurd this (hr2_not_inl true)
            | false =>
              have hc_lt : c < 7 + p := by
                by_contra hge
                rw [lGD _ _ (by rw [hacc1_len]; omega)] at hc_st
                cases hc_st
              have hc_ne : c ≠ (i : ℕ) := by
                intro heq; subst heq; rw [hacc1_i] at hc_st; cases hc_st
              exact ⟨by simp [hop'], c, hc_lt, hc_ne, Or.inl rfl⟩
        · subst hic
          cases ha_st : acc1.1.getD a (Sum.inl false) with
          | inl ab =>
            have : r2 = Sum.inl (ab || b) := by
              rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, ha_st, hacc1_i]; rfl
            exact absurd this (hr2_not_inl _)
          | inr aw =>
            cases b with
            | true =>
              have : r2 = Sum.inl true := by
                rw [hr2, hop', hins, hgi, List.map_cons, List.map_cons, List.map_nil, ha_st, hacc1_i]; rfl
              exact absurd this (hr2_not_inl true)
            | false =>
              have ha_lt : a < 7 + p := by
                by_contra hge
                rw [lGD _ _ (by rw [hacc1_len]; omega)] at ha_st
                cases ha_st
              have ha_ne : a ≠ (i : ℕ) := by
                intro heq; subst heq; rw [hacc1_i] at ha_st; cases ha_st
              exact ⟨by simp [hop'], a, ha_lt, ha_ne, Or.inr rfl⟩
      · simp [hgi] at hglen
    · have hop' : g.op = GateOp.not := hop
      have hle1 : g.inputs.length ≤ 1 := hgnot hop'
      rcases hgi : g.inputs with _ | ⟨a, _ | ⟨c, tl⟩⟩
      · simp [hgi] at hmem_p
      · simp [hgi] at hmem_p
        subst a
        have : r2 = Sum.inl (!b) := by
          rw [hr2, hop', hins, hgi, List.map_cons, List.map_nil, hacc1_i]; rfl
        exact absurd this (hr2_not_inl _)
      · simp [hgi] at hle1
  obtain ⟨hop_eq, u, hu_lt, hu_ne, hu_ins⟩ := hex_u
  exact ⟨hgs8, p, hp, u, hu_lt, hu_ne, hop_eq, hu_ins, huniq⟩

lemma contra_redundant_gate (gs : List Gate) (hout : ℕ)
    (hnok : ∀ g ∈ gs, NOk g)
    (hlen : gs.length = 8)
    (hev : ∀ x : Fin 7 → Bool, (q3 gs (List.ofFn x)).getD hout false = fTarget x)
    (p : ℕ) (hp : p < 8) (i : Fin 7)
    (hred : ∀ x : Fin 7 → Bool,
      let w := q3 (gs.take p) (List.ofFn x)
      (gs[p]'(by omega)).op.eval ((gs[p]'(by omega)).inputs.map fun a => w.getD a false) = x i) :
    False := by
  set pre := gs.take p
  set post := gs.drop (p + 1)
  have hsplit : gs = pre ++ (gs[p]'(by omega)) :: post := by
    have h1 := List.take_append_drop p gs
    have h2 : gs.drop p = (gs[p]'(by omega)) :: gs.drop (p + 1) := List.drop_eq_getElem_cons (by omega)
    rw [h2] at h1; exact h1.symm
  set g0 : Gate := ⟨GateOp.and, [(i : ℕ)]⟩
  set gs' := pre ++ g0 :: post
  have hgs'_ok : ∀ g ∈ gs', Ok g := by
    intro g hg
    simp only [gs', List.mem_append, List.mem_cons] at hg
    rcases hg with h1 | rfl | h2
    · exact (hnok g (by rw [hsplit]; simp [h1])).1
    · exact ⟨Or.inl rfl, by simp [g0]⟩
    · exact (hnok g (by rw [hsplit]; simp [h2])).1
  have hgs'_eval : ∀ x : Fin 7 → Bool, q3 gs' (List.ofFn x) = q3 gs (List.ofFn x) := by
    intro x
    conv_rhs => rw [hsplit]
    simp only [gs', zd]
    change q3 post (q3 pre (List.ofFn x) ++ [g0.op.eval (g0.inputs.map fun a => (q3 pre (List.ofFn x)).getD a false)]) =
      q3 post (q3 pre (List.ofFn x) ++ [(gs[p]'(by omega)).op.eval ((gs[p]'(by omega)).inputs.map fun a => (q3 pre (List.ofFn x)).getD a false)])
    have hget : (q3 pre (List.ofFn x)).getD (i : ℕ) false = x i := by
      rw [q3_getD_lt pre (List.ofFn x) (i : ℕ) (by rw [List.length_ofFn]; exact i.isLt)]
      exact getD_ofFn7 x false (i : ℕ) i.isLt
    have hg0_val : g0.op.eval (g0.inputs.map fun a => (q3 pre (List.ofFn x)).getD a false) = x i := by
      simp only [g0, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, hget]
    rw [hg0_val, hred x]
  let initId : List Stat := List.ofFn (fun j : Fin 7 => Sum.inr (j : ℕ))
  have hinv0 : ∀ x : Fin 7 → Bool, Inv 7 (List.ofFn x) (List.ofFn x) (initId, []) := by
    intro x
    refine ⟨by simp only [initId, List.length_ofFn], ?_⟩
    intro k
    by_cases hk : k < 7
    · simp only [List.length_nil, add_zero]
      rw [show initId.getD k (Sum.inl false) = Sum.inr k from getD_ofFn7 (fun j : Fin 7 => Sum.inr (j : ℕ)) _ k hk]
      exact ⟨hk, rfl⟩
    · rw [lGD _ _ (by simp only [initId, List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
      exact ⟨trivial, rfl⟩
  set acc := elim 7 gs' (initId, [])
  have hinv : ∀ x : Fin 7 → Bool, Inv 7 (List.ofFn x) (q3 gs' (List.ofFn x)) acc :=
    fun x => j7 7 _ (by simp only [List.length_ofFn]) gs' _ _ hgs'_ok (hinv0 x)
  have hacc_len : acc.2.length ≤ 7 := by
    set acc1 := elim 7 pre (initId, [])
    have hg0_none : (qg g0.op (7 + acc1.2.length) (g0.inputs.map fun a => acc1.1.getD a (Sum.inl false))).1 = none := by
      simp only [g0, List.map_cons, List.map_nil, qg]
      cases acc1.1.getD (i : ℕ) (Sum.inl false) <;> rfl
    have hacc2 : (qa 7 acc1 g0).2.length = acc1.2.length := qa_len_of_none 7 acc1 g0 hg0_none
    have h1 : acc1.2.length ≤ pre.length := by
      have := q29 7 pre (initId, [])
      simpa using this
    have h2 : acc.2.length ≤ (qa 7 acc1 g0).2.length + post.length := by
      have : acc = elim 7 post (qa 7 acc1 g0) := by simp [acc, gs', jz, k4, acc1]
      rw [this]; exact q29 7 post _
    have hpre_l : pre.length = p := by simp only [pre, List.length_take, hlen]; omega
    have hpost_l : post.length = 7 - p := by simp only [post, List.length_drop, hlen]; omega
    omega
  have hcs7 : HasCircuitSize 7 fTarget 7 := by
    cases hst : acc.1.getD hout (Sum.inl false) with
    | inl c =>
      exfalso
      have h0 := ((hinv (asg7 0)).2 hout).2
      have h1 := ((hinv (asg7 127)).2 hout).2
      rw [hst, hgs'_eval, hev] at h0 h1
      have hf0 : fTarget (asg7 0) = false := by decide
      have hf1 : fTarget (asg7 127) = true := by decide
      rw [hf0] at h0; rw [hf1] at h1
      cases c <;> simp [ze] at h0 h1
    | inr j =>
      refine ⟨⟨acc.2, j⟩, q156 7 gs' _ (by simp), hacc_len, ?_⟩
      intro x
      have h := ((hinv x).2 hout).2
      rw [hst, hgs'_eval, hev] at h
      exact h
  obtain ⟨s', hs', hr⟩ := q70 6 fTarget 0 true 7
    ⟨asg7 8, by decide⟩ ⟨asg7 0, asg7 8, by decide⟩ hcs7
  have h7 := lb_x0_1 s' hr
  omega


lemma kill_and_gate (gs : List Gate) (hout : ℕ)
    (hnok : ∀ g ∈ gs, NOk g) (h8 : gs.length = 8)
    (hev : ∀ x : Fin 7 → Bool, (q3 gs (List.ofFn x)).getD hout false = fTarget x)
    (i : Fin 7) (hi_lt : (i : ℕ) < 4) (hout_ne : hout ≠ (i : ℕ))
    (pi : ℕ) (hpi : pi < gs.length) (ui : ℕ)
    (hop : (gs[pi]'hpi).op = GateOp.and)
    (hins : (gs[pi]'hpi).inputs = [(i : ℕ), ui] ∨ (gs[pi]'hpi).inputs = [ui, (i : ℕ)])
    (huniq : ∀ q : ℕ, (hq : q < gs.length) → q ≠ pi → (i : ℕ) ∉ (gs[q]'hq).inputs)
    (hu_ind : ∀ x y : Fin 7 → Bool, x 4 = y 4 → x 5 = y 5 → x 6 = y 6 →
      (q3 (gs.take pi) (List.ofFn x)).getD ui false = (q3 (gs.take pi) (List.ofFn y)).getD ui false)
    (htest : ∀ c4 c5 c6 : Bool, ∃ a : Fin 7 → Bool,
      a 4 = c4 ∧ a 5 = c5 ∧ a 6 = c6 ∧ fTarget (Function.update a i false) ≠ fTarget (Function.update a i true)) :
    False := by
  apply contra_redundant_gate gs hout hnok h8 hev pi (by omega) i
  intro x
  have h4ne : (4 : Fin 7) ≠ i := fun e => by rw [← e] at hi_lt; exact absurd hi_lt (by decide)
  have h5ne : (5 : Fin 7) ≠ i := fun e => by rw [← e] at hi_lt; exact absurd hi_lt (by decide)
  have h6ne : (6 : Fin 7) ≠ i := fun e => by rw [← e] at hi_lt; exact absurd hi_lt (by decide)
  have hu_true : (q3 (gs.take pi) (List.ofFn x)).getD ui false = true := by
    by_contra hfls
    have hfls' : (q3 (gs.take pi) (List.ofFn x)).getD ui false = false := by
      cases h : (q3 (gs.take pi) (List.ofFn x)).getD ui false <;> simp_all
    obtain ⟨a, ha4, ha5, ha6, hne⟩ := htest (x 4) (x 5) (x 6)
    set a0 := Function.update a i false
    set a1 := Function.update a i true
    have ha0_u : (q3 (gs.take pi) (List.ofFn a0)).getD ui false = false := by
      rw [hu_ind a0 x (by simp [a0, fUN h4ne, ha4]) (by simp [a0, fUN h5ne, ha5]) (by simp [a0, fUN h6ne, ha6])]
      exact hfls'
    have ha1_u : (q3 (gs.take pi) (List.ofFn a1)).getD ui false = false := by
      rw [hu_ind a1 x (by simp [a1, fUN h4ne, ha4]) (by simp [a1, fUN h5ne, ha5]) (by simp [a1, fUN h6ne, ha6])]
      exact hfls'
    apply hne
    rw [← hev a0, ← hev a1]
    set pre := gs.take pi
    set post := gs.drop (pi + 1)
    have hsplit : gs = pre ++ (gs[pi]'hpi) :: post := by
      have h1 := List.take_append_drop pi gs
      have h2 : gs.drop pi = (gs[pi]'hpi) :: gs.drop (pi + 1) := List.drop_eq_getElem_cons hpi
      rw [h2] at h1; exact h1.symm
    have hpre_len : pre.length = pi := by simp only [pre, List.length_take]; omega
    have hpre_no : ∀ g' ∈ pre, ∀ k ∈ g'.inputs, k ≠ (i : ℕ) := by
      intro g' hg' k hk heq
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqp : q < pi := by omega
      have hqgs : q < gs.length := by omega
      have heqg : pre[q]'hq = gs[q]'hqgs := by simp [pre]
      rw [heqg] at hk; exact huniq q hqgs (by omega) (heq ▸ hk)
    have hpost_no : ∀ g' ∈ post, ∀ k ∈ g'.inputs, k ≠ (i : ℕ) := by
      intro g' hg' k hk heq
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqgs : pi + 1 + q < gs.length := by simp [post] at hq; omega
      have heqg : post[q]'hq = gs[pi + 1 + q]'hqgs := by simp [post]
      rw [heqg] at hk; exact huniq (pi + 1 + q) hqgs (by omega) (heq ▸ hk)
    set w0 := q3 pre (List.ofFn a0)
    set w1 := q3 pre (List.ofFn a1)
    have hpre_ag : ∀ k, k ≠ (i : ℕ) → w0.getD k false = w1.getD k false := by
      apply q3_agree_outside (fun k => k = (i : ℕ)) pre hpre_no (List.ofFn a0) (List.ofFn a1) (by simp only [List.length_ofFn])
      intro k hk
      by_cases hk7 : k < 7
      · rw [getD_ofFn7 _ _ k hk7, getD_ofFn7 _ _ k hk7]
        have hne' : (⟨k, hk7⟩ : Fin 7) ≠ i := fun e => hk (congrArg Fin.val e)
        simp only [a0, a1, fUN hne']
      · rw [lGD _ _ (by rw [List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
    have hg0 : (gs[pi]'hpi).op.eval ((gs[pi]'hpi).inputs.map fun k => w0.getD k false) = false := by
      rw [hop]; rcases hins with hi | hi <;>
        simp only [hi, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, ha0_u, Bool.false_and, Bool.and_false]
    have hg1 : (gs[pi]'hpi).op.eval ((gs[pi]'hpi).inputs.map fun k => w1.getD k false) = false := by
      rw [hop]; rcases hins with hi | hi <;>
        simp only [hi, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, ha1_u, Bool.false_and, Bool.and_false]
    have hw0_len : w0.length = 7 + pi := by simp only [w0, qu, List.length_ofFn, hpre_len]
    have hw1_len : w1.length = 7 + pi := by simp only [w1, qu, List.length_ofFn, hpre_len]
    have hq0 : q3 gs (List.ofFn a0) = q3 post (w0 ++ [false]) := by
      rw [hsplit, zd]; change q3 post (w0 ++ [(gs[pi]'hpi).op.eval _]) = _; rw [hg0]
    have hq1 : q3 gs (List.ofFn a1) = q3 post (w1 ++ [false]) := by
      rw [hsplit, zd]; change q3 post (w1 ++ [(gs[pi]'hpi).op.eval _]) = _; rw [hg1]
    rw [hq0, hq1]
    apply q3_agree_outside (fun k => k = (i : ℕ)) post hpost_no _ _ (by simp [hw0_len, hw1_len])
    · intro k hk
      by_cases hkp : k = 7 + pi
      · subst hkp; rw [z2 _ _ _ _ hw0_len, z2 _ _ _ _ hw1_len]
      · rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]; exact hpre_ag k hk
    · exact hout_ne
  have hxi : (q3 (gs.take pi) (List.ofFn x)).getD (i : ℕ) false = x i := by
    rw [q3_getD_lt _ _ (i : ℕ) (by rw [List.length_ofFn]; exact i.isLt)]
    exact getD_ofFn7 x false (i : ℕ) i.isLt
  dsimp only
  rw [hop]
  rcases hins with hi | hi <;>
    simp only [hi, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, hu_true, hxi, Bool.and_true, Bool.true_and]

lemma kill_or_gate (gs : List Gate) (hout : ℕ)
    (hnok : ∀ g ∈ gs, NOk g) (h8 : gs.length = 8)
    (hev : ∀ x : Fin 7 → Bool, (q3 gs (List.ofFn x)).getD hout false = fTarget x)
    (i : Fin 7) (hi_lt : (i : ℕ) < 4) (hout_ne : hout ≠ (i : ℕ))
    (pi : ℕ) (hpi : pi < gs.length) (ui : ℕ)
    (hop : (gs[pi]'hpi).op = GateOp.or)
    (hins : (gs[pi]'hpi).inputs = [(i : ℕ), ui] ∨ (gs[pi]'hpi).inputs = [ui, (i : ℕ)])
    (huniq : ∀ q : ℕ, (hq : q < gs.length) → q ≠ pi → (i : ℕ) ∉ (gs[q]'hq).inputs)
    (hu_ind : ∀ x y : Fin 7 → Bool, x 4 = y 4 → x 5 = y 5 → x 6 = y 6 →
      (q3 (gs.take pi) (List.ofFn x)).getD ui false = (q3 (gs.take pi) (List.ofFn y)).getD ui false)
    (htest : ∀ c4 c5 c6 : Bool, ∃ a : Fin 7 → Bool,
      a 4 = c4 ∧ a 5 = c5 ∧ a 6 = c6 ∧ fTarget (Function.update a i false) ≠ fTarget (Function.update a i true)) :
    False := by
  apply contra_redundant_gate gs hout hnok h8 hev pi (by omega) i
  intro x
  have h4ne : (4 : Fin 7) ≠ i := fun e => by rw [← e] at hi_lt; exact absurd hi_lt (by decide)
  have h5ne : (5 : Fin 7) ≠ i := fun e => by rw [← e] at hi_lt; exact absurd hi_lt (by decide)
  have h6ne : (6 : Fin 7) ≠ i := fun e => by rw [← e] at hi_lt; exact absurd hi_lt (by decide)
  have hu_fls : (q3 (gs.take pi) (List.ofFn x)).getD ui false = false := by
    by_contra htr
    have htr' : (q3 (gs.take pi) (List.ofFn x)).getD ui false = true := by
      cases h : (q3 (gs.take pi) (List.ofFn x)).getD ui false <;> simp_all
    obtain ⟨a, ha4, ha5, ha6, hne⟩ := htest (x 4) (x 5) (x 6)
    set a0 := Function.update a i false
    set a1 := Function.update a i true
    have ha0_u : (q3 (gs.take pi) (List.ofFn a0)).getD ui false = true := by
      rw [hu_ind a0 x (by simp [a0, fUN h4ne, ha4]) (by simp [a0, fUN h5ne, ha5]) (by simp [a0, fUN h6ne, ha6])]
      exact htr'
    have ha1_u : (q3 (gs.take pi) (List.ofFn a1)).getD ui false = true := by
      rw [hu_ind a1 x (by simp [a1, fUN h4ne, ha4]) (by simp [a1, fUN h5ne, ha5]) (by simp [a1, fUN h6ne, ha6])]
      exact htr'
    apply hne
    rw [← hev a0, ← hev a1]
    set pre := gs.take pi
    set post := gs.drop (pi + 1)
    have hsplit : gs = pre ++ (gs[pi]'hpi) :: post := by
      have h1 := List.take_append_drop pi gs
      have h2 : gs.drop pi = (gs[pi]'hpi) :: gs.drop (pi + 1) := List.drop_eq_getElem_cons hpi
      rw [h2] at h1; exact h1.symm
    have hpre_len : pre.length = pi := by simp only [pre, List.length_take]; omega
    have hpre_no : ∀ g' ∈ pre, ∀ k ∈ g'.inputs, k ≠ (i : ℕ) := by
      intro g' hg' k hk heq
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqp : q < pi := by omega
      have hqgs : q < gs.length := by omega
      have heqg : pre[q]'hq = gs[q]'hqgs := by simp [pre]
      rw [heqg] at hk; exact huniq q hqgs (by omega) (heq ▸ hk)
    have hpost_no : ∀ g' ∈ post, ∀ k ∈ g'.inputs, k ≠ (i : ℕ) := by
      intro g' hg' k hk heq
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqgs : pi + 1 + q < gs.length := by simp [post] at hq; omega
      have heqg : post[q]'hq = gs[pi + 1 + q]'hqgs := by simp [post]
      rw [heqg] at hk; exact huniq (pi + 1 + q) hqgs (by omega) (heq ▸ hk)
    set w0 := q3 pre (List.ofFn a0)
    set w1 := q3 pre (List.ofFn a1)
    have hpre_ag : ∀ k, k ≠ (i : ℕ) → w0.getD k false = w1.getD k false := by
      apply q3_agree_outside (fun k => k = (i : ℕ)) pre hpre_no (List.ofFn a0) (List.ofFn a1) (by simp only [List.length_ofFn])
      intro k hk
      by_cases hk7 : k < 7
      · rw [getD_ofFn7 _ _ k hk7, getD_ofFn7 _ _ k hk7]
        have hne' : (⟨k, hk7⟩ : Fin 7) ≠ i := fun e => hk (congrArg Fin.val e)
        simp only [a0, a1, fUN hne']
      · rw [lGD _ _ (by rw [List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
    have hg0 : (gs[pi]'hpi).op.eval ((gs[pi]'hpi).inputs.map fun k => w0.getD k false) = true := by
      rw [hop]; rcases hins with hi | hi <;>
        simp only [hi, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, ha0_u, Bool.true_or, Bool.or_true]
    have hg1 : (gs[pi]'hpi).op.eval ((gs[pi]'hpi).inputs.map fun k => w1.getD k false) = true := by
      rw [hop]; rcases hins with hi | hi <;>
        simp only [hi, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, ha1_u, Bool.true_or, Bool.or_true]
    have hw0_len : w0.length = 7 + pi := by simp only [w0, qu, List.length_ofFn, hpre_len]
    have hw1_len : w1.length = 7 + pi := by simp only [w1, qu, List.length_ofFn, hpre_len]
    have hq0 : q3 gs (List.ofFn a0) = q3 post (w0 ++ [true]) := by
      rw [hsplit, zd]; change q3 post (w0 ++ [(gs[pi]'hpi).op.eval _]) = _; rw [hg0]
    have hq1 : q3 gs (List.ofFn a1) = q3 post (w1 ++ [true]) := by
      rw [hsplit, zd]; change q3 post (w1 ++ [(gs[pi]'hpi).op.eval _]) = _; rw [hg1]
    rw [hq0, hq1]
    apply q3_agree_outside (fun k => k = (i : ℕ)) post hpost_no _ _ (by simp [hw0_len, hw1_len])
    · intro k hk
      by_cases hkp : k = 7 + pi
      · subst hkp; rw [z2 _ _ _ _ hw0_len, z2 _ _ _ _ hw1_len]
      · rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]; exact hpre_ag k hk
    · exact hout_ne
  have hxi : (q3 (gs.take pi) (List.ofFn x)).getD (i : ℕ) false = x i := by
    rw [q3_getD_lt _ _ (i : ℕ) (by rw [List.length_ofFn]; exact i.isLt)]
    exact getD_ofFn7 x false (i : ℕ) i.isLt
  dsimp only
  rw [hop]
  rcases hins with hi | hi <;>
    simp only [hi, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, hu_fls, hxi, Bool.or_false, Bool.false_or]

theorem lower9 (s : ℕ) (h : HasCircuitSize 7 fTarget s) : 9 ≤ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hfan, hsz, hevC⟩ := h
  set gs := C.gates.map vg with hgs_def
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact q45 g0 (hfan g0 hg0)
  have hlen_le : gs.length ≤ 8 := by
    have : gs.length = C.size := by simp [gs, Circuit.size]
    omega
  have hev : ∀ x : Fin 7 → Bool, (q3 gs (List.ofFn x)).getD C.output false = fTarget x := by
    intro x; rw [hgs_def, jd, ← hevC x]; rfl
  obtain ⟨h8, p0, hp0, u0, hu0_lt, hu0_ne, hop0, hins0, huniq0⟩ :=
    unique_gate gs C.output hnok hlen_le hev 0 true
      ⟨asg7 8, by decide⟩ ⟨asg7 0, asg7 8, by decide⟩ lb_x0_1
  obtain ⟨_, p1, hp1, u1, hu1_lt, hu1_ne, hop1, hins1, huniq1⟩ :=
    unique_gate gs C.output hnok hlen_le hev 1 true
      ⟨asg7 4, by decide⟩ ⟨asg7 0, asg7 4, by decide⟩ lb_x1_1
  obtain ⟨_, p2, hp2, u2, hu2_lt, hu2_ne, hop2, hins2, huniq2⟩ :=
    unique_gate gs C.output hnok hlen_le hev 2 false
      ⟨asg7 2, by decide⟩ ⟨asg7 0, asg7 9, by decide⟩ lb_x2_0
  obtain ⟨_, p3, hp3, u3, hu3_lt, hu3_ne, hop3, hins3, huniq3⟩ :=
    unique_gate gs C.output hnok hlen_le hev 3 false
      ⟨asg7 1, by decide⟩ ⟨asg7 0, asg7 6, by decide⟩ lb_x3_0
  simp only [↓reduceIte, Bool.false_eq_true] at hop0 hop1 hop2 hop3
  change u0 ≠ 0 at hu0_ne
  change u1 ≠ 1 at hu1_ne
  change u2 ≠ 2 at hu2_ne
  change u3 ≠ 3 at hu3_ne
  change (gs[p0]'hp0).inputs = [0, u0] ∨ (gs[p0]'hp0).inputs = [u0, 0] at hins0
  change (gs[p1]'hp1).inputs = [1, u1] ∨ (gs[p1]'hp1).inputs = [u1, 1] at hins1
  change (gs[p2]'hp2).inputs = [2, u2] ∨ (gs[p2]'hp2).inputs = [u2, 2] at hins2
  change (gs[p3]'hp3).inputs = [3, u3] ∨ (gs[p3]'hp3).inputs = [u3, 3] at hins3
  change ∀ q : ℕ, (hq : q < gs.length) → q ≠ p0 → 0 ∉ (gs[q]'hq).inputs at huniq0
  change ∀ q : ℕ, (hq : q < gs.length) → q ≠ p1 → 1 ∉ (gs[q]'hq).inputs at huniq1
  change ∀ q : ℕ, (hq : q < gs.length) → q ≠ p2 → 2 ∉ (gs[q]'hq).inputs at huniq2
  change ∀ q : ℕ, (hq : q < gs.length) → q ≠ p3 → 3 ∉ (gs[q]'hq).inputs at huniq3
  have hout_ne0 : C.output ≠ 0 := by
    intro e; have := hev (asg7 1); rw [e, q3_getD_lt _ _ 0 (by simp only [List.length_ofFn]; decide)] at this; exact absurd this (by decide)
  have hout_ne1 : C.output ≠ 1 := by
    intro e; have := hev (asg7 2); rw [e, q3_getD_lt _ _ 1 (by simp only [List.length_ofFn]; decide)] at this; exact absurd this (by decide)
  have hout_ne2 : C.output ≠ 2 := by
    intro e; have := hev (asg7 4); rw [e, q3_getD_lt _ _ 2 (by simp only [List.length_ofFn]; decide)] at this; exact absurd this (by decide)
  have hout_ne3 : C.output ≠ 3 := by
    intro e; have := hev (asg7 8); rw [e, q3_getD_lt _ _ 3 (by simp only [List.length_ofFn]; decide)] at this; exact absurd this (by decide)
  have hp0_ne_p1 : p0 ≠ p1 := by
    intro heq
    have h1in : 1 ∈ (gs[p0]'hp0).inputs := by
      have h1' : 1 ∈ (gs[p1]'hp1).inputs := by rcases hins1 with h1 | h1 <;> simp [h1]
      simpa [heq] using h1'
    have h01 : (gs[p0]'hp0).inputs = [0, 1] ∨ (gs[p0]'hp0).inputs = [1, 0] := by
      rcases hins0 with h0 | h0
      · rw [h0] at h1in; simp at h1in; subst u0; exact Or.inl h0
      · rw [h0] at h1in; simp at h1in; subst u0; exact Or.inr h0
    set a := asg7 4
    set b := asg7 6
    have hab : fTarget a ≠ fTarget b := by decide
    apply hab
    rw [← hev a, ← hev b]
    set pre := gs.take p0
    set post := gs.drop (p0 + 1)
    have hsplit : gs = pre ++ (gs[p0]'hp0) :: post := by
      have h1 := List.take_append_drop p0 gs
      have h2 : gs.drop p0 = (gs[p0]'hp0) :: gs.drop (p0 + 1) := List.drop_eq_getElem_cons hp0
      rw [h2] at h1; exact h1.symm
    have hpre_len : pre.length = p0 := by simp [pre]; omega
    have hpre_no : ∀ g' ∈ pre, ∀ k ∈ g'.inputs, ¬ (k = 0 ∨ k = 1) := by
      intro g' hg' k hk hbad
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqgs : q < gs.length := by omega
      have heqg : pre[q]'hq = gs[q]'hqgs := by simp [pre]
      have hqp : q ≠ p0 := by omega
      rw [heqg] at hk
      rcases hbad with rfl | rfl
      · exact huniq0 q hqgs hqp hk
      · exact huniq1 q hqgs (heq ▸ hqp) hk
    have hpost_no : ∀ g' ∈ post, ∀ k ∈ g'.inputs, ¬ (k = 0 ∨ k = 1) := by
      intro g' hg' k hk hbad
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqgs : p0 + 1 + q < gs.length := by simp [post] at hq; omega
      have heqg : post[q]'hq = gs[p0 + 1 + q]'hqgs := by simp [post]
      rw [heqg] at hk
      rcases hbad with rfl | rfl
      · exact huniq0 (p0 + 1 + q) hqgs (by omega) hk
      · exact huniq1 (p0 + 1 + q) hqgs (by omega) hk
    set wa := q3 pre (List.ofFn a)
    set wb := q3 pre (List.ofFn b)
    have hpre_ag : ∀ k, ¬ (k = 0 ∨ k = 1) → wa.getD k false = wb.getD k false := by
      apply q3_agree_outside (fun k => k = 0 ∨ k = 1) pre hpre_no (List.ofFn a) (List.ofFn b) (by simp only [List.length_ofFn])
      intro k hk
      by_cases hk7 : k < 7
      · rw [getD_ofFn7 _ _ k hk7, getD_ofFn7 _ _ k hk7]
        have hk2 : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases hk2 with rfl | rfl | rfl | rfl | rfl <;> simp only [a, b, asg7] <;> rfl
      · rw [lGD _ _ (by rw [List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
    have hwa_0 : wa.getD 0 false = false := by rw [q3_getD_lt pre _ 0 (by simp only [List.length_ofFn]; decide)]; decide
    have hwb_0 : wb.getD 0 false = false := by rw [q3_getD_lt pre _ 0 (by simp only [List.length_ofFn]; decide)]; decide
    have hga : (gs[p0]'hp0).op.eval ((gs[p0]'hp0).inputs.map fun k => wa.getD k false) = false := by
      rw [hop0]; rcases h01 with h01 | h01 <;>
        simp only [h01, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, hwa_0, Bool.false_and, Bool.and_false]
    have hgb : (gs[p0]'hp0).op.eval ((gs[p0]'hp0).inputs.map fun k => wb.getD k false) = false := by
      rw [hop0]; rcases h01 with h01 | h01 <;>
        simp only [h01, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, hwb_0, Bool.false_and, Bool.and_false]
    have hwa_len : wa.length = 7 + p0 := by simp only [wa, qu, List.length_ofFn, hpre_len]
    have hwb_len : wb.length = 7 + p0 := by simp only [wb, qu, List.length_ofFn, hpre_len]
    have hq_a : q3 gs (List.ofFn a) = q3 post (wa ++ [false]) := by
      rw [hsplit, zd]; change q3 post (wa ++ [(gs[p0]'hp0).op.eval _]) = _; rw [hga]
    have hq_b : q3 gs (List.ofFn b) = q3 post (wb ++ [false]) := by
      rw [hsplit, zd]; change q3 post (wb ++ [(gs[p0]'hp0).op.eval _]) = _; rw [hgb]
    rw [hq_a, hq_b]
    apply q3_agree_outside (fun k => k = 0 ∨ k = 1) post hpost_no _ _ (by simp [hwa_len, hwb_len])
    · intro k hk
      by_cases hkp : k = 7 + p0
      · subst hkp; rw [z2 _ _ _ _ hwa_len, z2 _ _ _ _ hwb_len]
      · rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]; exact hpre_ag k hk
    · intro hbad; rcases hbad with h | h <;> exact absurd h (by assumption)
  have hp2_ne_p3 : p2 ≠ p3 := by
    intro heq
    have h3in : 3 ∈ (gs[p2]'hp2).inputs := by
      have h3' : 3 ∈ (gs[p3]'hp3).inputs := by rcases hins3 with h3 | h3 <;> simp [h3]
      simpa [heq] using h3'
    have h23 : (gs[p2]'hp2).inputs = [2, 3] ∨ (gs[p2]'hp2).inputs = [3, 2] := by
      rcases hins2 with h2 | h2
      · rw [h2] at h3in; simp at h3in; subst u2; exact Or.inl h2
      · rw [h2] at h3in; simp at h3in; subst u2; exact Or.inr h2
    set a := asg7 6
    set b := asg7 10
    have hab : fTarget a ≠ fTarget b := by decide
    apply hab
    rw [← hev a, ← hev b]
    set pre := gs.take p2
    set post := gs.drop (p2 + 1)
    have hsplit : gs = pre ++ (gs[p2]'hp2) :: post := by
      have h1 := List.take_append_drop p2 gs
      have h2 : gs.drop p2 = (gs[p2]'hp2) :: gs.drop (p2 + 1) := List.drop_eq_getElem_cons hp2
      rw [h2] at h1; exact h1.symm
    have hpre_len : pre.length = p2 := by simp [pre]; omega
    have hpre_no : ∀ g' ∈ pre, ∀ k ∈ g'.inputs, ¬ (k = 2 ∨ k = 3) := by
      intro g' hg' k hk hbad
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqgs : q < gs.length := by omega
      have heqg : pre[q]'hq = gs[q]'hqgs := by simp [pre]
      have hqp : q ≠ p2 := by omega
      rw [heqg] at hk
      rcases hbad with rfl | rfl
      · exact huniq2 q hqgs hqp hk
      · exact huniq3 q hqgs (heq ▸ hqp) hk
    have hpost_no : ∀ g' ∈ post, ∀ k ∈ g'.inputs, ¬ (k = 2 ∨ k = 3) := by
      intro g' hg' k hk hbad
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqgs : p2 + 1 + q < gs.length := by simp [post] at hq; omega
      have heqg : post[q]'hq = gs[p2 + 1 + q]'hqgs := by simp [post]
      rw [heqg] at hk
      rcases hbad with rfl | rfl
      · exact huniq2 (p2 + 1 + q) hqgs (by omega) hk
      · exact huniq3 (p2 + 1 + q) hqgs (by omega) hk
    set wa := q3 pre (List.ofFn a)
    set wb := q3 pre (List.ofFn b)
    have hpre_ag : ∀ k, ¬ (k = 2 ∨ k = 3) → wa.getD k false = wb.getD k false := by
      apply q3_agree_outside (fun k => k = 2 ∨ k = 3) pre hpre_no (List.ofFn a) (List.ofFn b) (by simp only [List.length_ofFn])
      intro k hk
      by_cases hk7 : k < 7
      · rw [getD_ofFn7 _ _ k hk7, getD_ofFn7 _ _ k hk7]
        have hk2 : k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases hk2 with rfl | rfl | rfl | rfl | rfl <;> simp only [a, b, asg7] <;> rfl
      · rw [lGD _ _ (by rw [List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
    have hwa_2 : wa.getD 2 false = true := by rw [q3_getD_lt pre _ 2 (by simp only [List.length_ofFn]; decide)]; decide
    have hwb_3 : wb.getD 3 false = true := by rw [q3_getD_lt pre _ 3 (by simp only [List.length_ofFn]; decide)]; decide
    have hga : (gs[p2]'hp2).op.eval ((gs[p2]'hp2).inputs.map fun k => wa.getD k false) = true := by
      rw [hop2]; rcases h23 with h23 | h23 <;>
        simp only [h23, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, hwa_2, Bool.true_or, Bool.or_true]
    have hgb : (gs[p2]'hp2).op.eval ((gs[p2]'hp2).inputs.map fun k => wb.getD k false) = true := by
      rw [hop2]; rcases h23 with h23 | h23 <;>
        simp only [h23, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, hwb_3, Bool.true_or, Bool.or_true]
    have hwa_len : wa.length = 7 + p2 := by simp only [wa, qu, List.length_ofFn, hpre_len]
    have hwb_len : wb.length = 7 + p2 := by simp only [wb, qu, List.length_ofFn, hpre_len]
    have hq_a : q3 gs (List.ofFn a) = q3 post (wa ++ [true]) := by
      rw [hsplit, zd]; change q3 post (wa ++ [(gs[p2]'hp2).op.eval _]) = _; rw [hga]
    have hq_b : q3 gs (List.ofFn b) = q3 post (wb ++ [true]) := by
      rw [hsplit, zd]; change q3 post (wb ++ [(gs[p2]'hp2).op.eval _]) = _; rw [hgb]
    rw [hq_a, hq_b]
    apply q3_agree_outside (fun k => k = 2 ∨ k = 3) post hpost_no _ _ (by simp [hwa_len, hwb_len])
    · intro k hk
      by_cases hkp : k = 7 + p2
      · subst hkp; rw [z2 _ _ _ _ hwa_len, z2 _ _ _ _ hwb_len]
      · rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]; exact hpre_ag k hk
    · intro hbad; rcases hbad with h | h <;> exact absurd h (by assumption)
  have hp0_ne_p2 : p0 ≠ p2 := by intro e; subst e; exact GateOp.noConfusion (hop0.symm.trans hop2)
  have hp0_ne_p3 : p0 ≠ p3 := by intro e; subst e; exact GateOp.noConfusion (hop0.symm.trans hop3)
  have hp1_ne_p2 : p1 ≠ p2 := by intro e; subst e; exact GateOp.noConfusion (hop1.symm.trans hop2)
  have hp1_ne_p3 : p1 ≠ p3 := by intro e; subst e; exact GateOp.noConfusion (hop1.symm.trans hop3)
  have hindep : ∀ m : ℕ, m ≤ p0 → m ≤ p1 → m ≤ p2 → m ≤ p3 →
      ∀ (x y : Fin 7 → Bool), x 4 = y 4 → x 5 = y 5 → x 6 = y 6 →
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 →
        (q3 (gs.take m) (List.ofFn x)).getD k false = (q3 (gs.take m) (List.ofFn y)).getD k false := by
    intro m hm0 hm1 hm2 hm3 x y h4 h5 h6 k hk0 hk1 hk2 hk3
    apply q3_agree_outside (fun j => j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) (gs.take m)
    · intro g' hg' a ha hbad
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg'
      have hqm : q < m := by simp at hq; omega
      have hqgs : q < gs.length := by omega
      have heqg : (gs.take m)[q]'hq = gs[q]'hqgs := by simp
      rw [heqg] at ha
      rcases hbad with rfl | rfl | rfl | rfl
      · exact huniq0 q hqgs (by omega) ha
      · exact huniq1 q hqgs (by omega) ha
      · exact huniq2 q hqgs (by omega) ha
      · exact huniq3 q hqgs (by omega) ha
    · simp only [List.length_ofFn]
    · intro j hj
      by_cases hj7 : j < 7
      · rw [getD_ofFn7 _ _ j hj7, getD_ofFn7 _ _ j hj7]
        have hj4 : j = 4 ∨ j = 5 ∨ j = 6 := by omega
        rcases hj4 with rfl | rfl | rfl
        · exact h4
        · exact h5
        · exact h6
      · rw [lGD _ _ (by rw [List.length_ofFn]; omega), lGD _ _ (by rw [List.length_ofFn]; omega)]
    · intro hbad; rcases hbad with rfl | rfl | rfl | rfl <;> contradiction
  have hmin : (p0 ≤ p1 ∧ p0 ≤ p2 ∧ p0 ≤ p3) ∨
      (p1 ≤ p0 ∧ p1 ≤ p2 ∧ p1 ≤ p3) ∨
      (p2 ≤ p0 ∧ p2 ≤ p1 ∧ p2 ≤ p3) ∨
      (p3 ≤ p0 ∧ p3 ≤ p1 ∧ p3 ≤ p2) := by omega
  rcases hmin with ⟨h01, h02, h03⟩ | ⟨h10, h12, h13⟩ | ⟨h20, h21, h23⟩ | ⟨h30, h31, h32⟩
  · have hu0_1 : u0 ≠ 1 := fun e => huniq1 p0 hp0 hp0_ne_p1 (by rcases hins0 with h | h <;> simp [h, e])
    have hu0_2 : u0 ≠ 2 := fun e => huniq2 p0 hp0 hp0_ne_p2 (by rcases hins0 with h | h <;> simp [h, e])
    have hu0_3 : u0 ≠ 3 := fun e => huniq3 p0 hp0 hp0_ne_p3 (by rcases hins0 with h | h <;> simp [h, e])
    exact kill_and_gate gs C.output hnok h8 hev 0 (by decide) hout_ne0 p0 hp0 u0 hop0 hins0 huniq0
      (fun x y h4 h5 h6 => hindep p0 le_rfl h01 h02 h03 x y h4 h5 h6 u0 hu0_ne hu0_1 hu0_2 hu0_3)
      (fun c4 c5 c6 => ⟨![false, false, false, true, c4, c5, c6], rfl, rfl, rfl, by cases c4 <;> cases c5 <;> cases c6 <;> decide⟩)
  · have hu1_0 : u1 ≠ 0 := fun e => huniq0 p1 hp1 hp0_ne_p1.symm (by rcases hins1 with h | h <;> simp [h, e])
    have hu1_2 : u1 ≠ 2 := fun e => huniq2 p1 hp1 hp1_ne_p2 (by rcases hins1 with h | h <;> simp [h, e])
    have hu1_3 : u1 ≠ 3 := fun e => huniq3 p1 hp1 hp1_ne_p3 (by rcases hins1 with h | h <;> simp [h, e])
    exact kill_and_gate gs C.output hnok h8 hev 1 (by decide) hout_ne1 p1 hp1 u1 hop1 hins1 huniq1
      (fun x y h4 h5 h6 => hindep p1 h10 le_rfl h12 h13 x y h4 h5 h6 u1 hu1_0 hu1_ne hu1_2 hu1_3)
      (fun c4 c5 c6 => ⟨![false, false, true, false, c4, c5, c6], rfl, rfl, rfl, by cases c4 <;> cases c5 <;> cases c6 <;> decide⟩)
  · have hu2_0 : u2 ≠ 0 := fun e => huniq0 p2 hp2 hp0_ne_p2.symm (by rcases hins2 with h | h <;> simp [h, e])
    have hu2_1 : u2 ≠ 1 := fun e => huniq1 p2 hp2 hp1_ne_p2.symm (by rcases hins2 with h | h <;> simp [h, e])
    have hu2_3 : u2 ≠ 3 := fun e => huniq3 p2 hp2 hp2_ne_p3 (by rcases hins2 with h | h <;> simp [h, e])
    exact kill_or_gate gs C.output hnok h8 hev 2 (by decide) hout_ne2 p2 hp2 u2 hop2 hins2 huniq2
      (fun x y h4 h5 h6 => hindep p2 h20 h21 le_rfl h23 x y h4 h5 h6 u2 hu2_0 hu2_1 hu2_ne hu2_3)
      (fun c4 c5 c6 => ⟨![false, true, false, false, c4, c5, c6], rfl, rfl, rfl, by cases c4 <;> cases c5 <;> cases c6 <;> decide⟩)
  · have hu3_0 : u3 ≠ 0 := fun e => huniq0 p3 hp3 hp0_ne_p3.symm (by rcases hins3 with h | h <;> simp [h, e])
    have hu3_1 : u3 ≠ 1 := fun e => huniq1 p3 hp3 hp1_ne_p3.symm (by rcases hins3 with h | h <;> simp [h, e])
    have hu3_2 : u3 ≠ 2 := fun e => huniq2 p3 hp3 hp2_ne_p3.symm (by rcases hins3 with h | h <;> simp [h, e])
    exact kill_or_gate gs C.output hnok h8 hev 3 (by decide) hout_ne3 p3 hp3 u3 hop3 hins3 huniq3
      (fun x y h4 h5 h6 => hindep p3 h30 h31 h32 le_rfl x y h4 h5 h6 u3 hu3_0 hu3_1 hu3_2 hu3_ne)
      (fun c4 c5 c6 => ⟨![true, false, false, false, c4, c5, c6], rfl, rfl, rfl, by cases c4 <;> cases c5 <;> cases c6 <;> decide⟩)

def monoC : Circuit :=
  ⟨[⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or,  [4, 5]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or,  [7, 9]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or,  [2, 11]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or,  [13, 14]⟩], 15⟩

lemma monoC_ok : Monotone2 monoC := by
  simp [Monotone2, monoC]

lemma monoC_eval : ∀ x : Fin 7 → Bool, monoC.eval (List.ofFn x) = fTarget x := by
  have heq : (fun x : Fin 7 → Bool => monoC.eval (List.ofFn x)) = fTarget := eq7 (by decide)
  exact congrFun heq

end PEqualNP.Outside.L_meta_114361

theorem PEqualNP.Outside.L_meta_114361 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082572387519423183511229417299962560 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082572387519423183511229417299962560 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s hs
  have h9 : 9 ≤ s := PEqualNP.Outside.L_meta_114361.lower9 s hs
  exact ⟨PEqualNP.Outside.L_meta_114361.monoC, PEqualNP.Outside.L_meta_114361.monoC_ok, by simp [PEqualNP.Outside.L_meta_114361.monoC, PEqualNP.CircuitLowerBounds.Circuit.size]; omega, PEqualNP.Outside.L_meta_114361.monoC_eval⟩
