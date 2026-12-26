import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_end_19
open List (length_append length_cons length_nil length_replicate length_reverse flatMap_cons flatMap_nil singleton_append append_assoc append_nil cons_append map_cons map_nil map_append reverse_cons reverse_reverse nil_append)
open PEqualBQP.UniformLanguages Turing
namespace Lang
abbrev Env:=List ℕ
def read(i:ℕ) (v:Env):ℕ:=v[i]?.getD 0
inductive Num:(Env→ℕ)→Prop
 | const (a:ℕ):Num (fun _=>a)
 | var (i:ℕ):Num (read i)
 | add {f g}:Num f→Num g→Num (fun v=>f v+g v)
 | sub {f g}:Num f→Num g→Num (fun v=>f v-g v)
 | mul {f g}:Num f→Num g→Num (fun v=>f v*g v)
inductive Print:(Env→Word)→Prop
 | fieldOf {f}:Num f→Print (fun v=>field (f v))
 | nil:Print (fun _=>[])
 | append {f g}:Print f→Print g→Print (fun v=>f v++g v)
end Lang
namespace Lang
theorem Num.pow{f} (hf:Num f) (k:ℕ):Num (fun v=>f v^k):=by
 induction k with
 | zero=>simpa using (Num.const 1)
 | succ k ih=>simp only[pow_succ]; exact ih.mul hf
end Lang
namespace CB
abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
def clearFrom(T:Tape (Option Bool)) (n:ℕ):Prop:=
 ∀i:ℕ,n≤ i→T.nth (i:ℤ)=none
theorem advance{s:ℕ}(M:Machine s)(u v:Cfg s)(n:ℕ)
  (h:TM0.step M u=some v) (hc:clearFrom u.Tape n):
  clearFrom v.Tape (n+1):=by
 simp only[TM0.step,Option.map_eq_some_iff] at h
 rcases h with ⟨⟨r,act⟩,hm,rfl⟩
 intro i hi
 cases act with
 | write a=>
  change (u.Tape.write a).nth (i:ℤ)=none
  rw[Tape.write_nth,ite_eq_right (by omega)]
  exact hc i (by omega)
 | move d=>
  change (u.Tape.move d).nth (i:ℤ)=none
  cases d with
  | left=>
   rw[Tape.move_left_nth,show (i:ℤ)-1=((i-1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
  | right=>
   rw[Tape.move_right_nth,show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
theorem emptyArea{s:ℕ}(M:Machine s)(w:Word)(k:ℕ)(z:Cfg s)
  (h:(tick M)^[k] (some (TM0.init (w.map some)))=some z):
  clearFrom z.Tape (w.length+k):=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at h
  subst z
  intro i hi
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i:ℤ)=none
  rw[Tape.mk'_nth_nat,ListBlank.nth_mk]
  exact List.getI_eq_default _ (by simpa using hi)
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at h
  cases ht:(tick M)^[k] (some (TM0.init (w.map some))) with
  | none=>
   rw[ht] at h
   change (none:Option (Cfg s))=some z at h
   cases h
  | some u=>
   rw[ht] at h
   exact advance M u z (w.length+k) h (ih u ht)
theorem output_bound{s:ℕ}(M:Machine s)(w v:Word)(t:ℕ)
  (h:OutputsWithin M w v t):v.length≤w.length+t:=by
 rcases h with ⟨z,⟨⟨⟨k,he⟩,hle⟩⟩,_,hr⟩
 change k≤t at hle
 by_contra! hgt
 have hm:w.length+t<(v.map some).length:=by simpa using hgt
 have hb:=emptyArea M w k z he (w.length+t) (by omega)
 rw[←Tape.right₀_nth,hr,ListBlank.nth_mk,List.getI_eq_getElem _ hm,
   List.getElem_map] at hb
 cases hb
theorem bump(n c k:ℕ):n+c*(n+1)^k+1≤(c+1)*(n+1)^(k+1):=by
 have hp:1≤(n+1)^k:=Nat.one_le_pow _ _ (by omega)
 have h1:(n+1)^k≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_right _ (by omega)
 have h2:n+1≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_left _ hp
 have h3:=Nat.mul_le_mul_left c h1
 rw[Nat.add_mul,one_mul]
 omega
end CB
namespace BindTM
abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
def inl{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+1+1):=⟨q.val,by omega⟩
def inr(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+1+1):=⟨s+1+q.val,by omega⟩
def liftC{a b:ℕ} (f:Fin (a+1)→Fin (b+1)) (z:Cfg a):Cfg b:=⟨f z.q,z.Tape⟩
def join{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+1):=fun q a=>
 if h:q.val<s+1 then
  match M ⟨q.val,h⟩ a with
  | some (j,u)=>some (inl r j,u)
  | none=>some (inr s (0:Fin (r+1)),.write a)
 else (N ⟨q.val-(s+1),by omega⟩ a).map (fun ju=>(inr s ju.1,ju.2))
theorem sim{a b:ℕ}(M:Machine a)(P:Machine b)(f:Fin (a+1)→Fin (b+1))
  (h:∀q c j u,M q c=some (j,u)→P (f q) c=some (f j,u))
  (x y:Cfg a) (k:ℕ) (he:(tick M)^[k] (some x)=some y):
  (tick P)^[k] (some (liftC f x))=some (liftC f y):=by
 induction k generalizing y with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he ⊢
  rw[he]
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hw:(tick M)^[k] (some x) with
  | none=>rw[hw] at he; change (none:Option (Cfg a))=some y at he; cases he
  | some z=>
   rw[hw] at he
   rw[ih z hw]
   change TM0.step M z=some y at he
   simp only[TM0.step,Option.map_eq_some_iff] at he
   rcases he with ⟨⟨j,u⟩,hh,rfl⟩
   change (P (f z.q) z.Tape.head).map _=_
   rw[h _ _ _ _ hh]
   cases u <;> rfl
theorem left_sim{s r:ℕ}(M:Machine s)(N:Machine r) (q c j u)
  (h:M q c=some (j,u)):join M N (inl r q) c=some (inl r j,u):=by
 simp[join,inl,q.isLt,h]
theorem right_step{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1)) (c):
  join M N (inr s q) c=(N q c).map (fun ju=>(inr s ju.1,ju.2)):=by
 have ha:¬(inr s q).val<s+1:=by simp only[inr]; omega
 simp only[join,dite_eq_right ha]
 have hq:(⟨(inr s q).val-(s+1),by simp only[inr]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp only[inr]
  omega
 rw[hq]
def Clean{s:ℕ} (M:Machine s) (x y:Word) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:Cfg s),k≤t∧(tick M)^[k] (some (TM0.init (x.map some)))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ (y.map some)
theorem transport{s r:ℕ}(M:Machine s)(N:Machine r)(x y:Word)(i j t l:ℕ)
  (h:Clean M x y i) (v:Cfg r) (hl:l≤j)
  (hr:(tick N)^[l] (some (TM0.init (y.map some)))=some v)
  (hn:TM0.step N v=none) (ht:j+(i+1)≤t):
  ∃k,k≤t∧(tick (join M N))^[k] (some (TM0.init (x.map some)))=
   some (liftC (inr s) v)∧TM0.step (join M N) (liftC (inr s) v)=none:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init (y.map some):Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init (y.map some)) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),htime,?_,?_⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init (x.map some):Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
theorem bind_clean{s r:ℕ}(M:Machine s)(N:Machine r)(x y z:Word)(i j t:ℕ)
  (h:Clean M x y i) (g:Clean N y z j) (ht:j+(i+1)≤t):
  Clean (join M N) x z t:=by
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 obtain ⟨k,hk,he,hh⟩:=transport M N x y i j t l h v hl hr hn ht
 exact ⟨k,liftC (inr s) v,hk,he,hh,hz⟩
def PC{ι:Type} (x y:ι→Word):Prop:=
 ∃(s:ℕ) (M:Machine s) (a p:ℕ),∀i,Clean M (x i) (y i) (a*((x i).length+1)^p)
theorem forget{s:ℕ}{M:Machine s}{x y:Word}{t:ℕ}(h:Clean M x y t):
  OutputsWithin M x y t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
 rw[hy]
 exact Tape.mk'_right₀ _ _
theorem clock{s:ℕ}{M:Machine s}{x y:Word}(a p b q:ℕ)
  (h:Clean M x y (a*(x.length+1)^p)):
  b*(y.length+1)^q+(a*(x.length+1)^p+1)≤
   ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q):=by
 let u:=x.length+1
 have hu:1≤u:=Nat.succ_pos _
 have ha:y.length+1≤(a+1)*u^(p+1):=
  le_trans (Nat.succ_le_succ (CB.output_bound M _ _ _ (forget h)))
   (CB.bump _ a p)
 have hM:a*u^p+1≤(a+1)*u^(p+(p+1)*q):=by
  calc
   _≤(a+1)*u^p:=by
    rw[Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
 have hN:b*(y.length+1)^q≤(b*(a+1)^q)*u^(p+(p+1)*q):=by
  calc
   _≤b*((a+1)*u^(p+1))^q:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
   _=(b*(a+1)^q)*u^((p+1)*q):=by rw[mul_pow,pow_mul,mul_assoc]
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
 rw[Nat.add_mul,Nat.add_comm _ (a*_+1)]
 exact Nat.add_le_add hM hN
theorem seqC{ι:Type}{x y z:ι→Word}(h:PC x y)(g:PC y z):
  PC x z:=by
 obtain ⟨s,M,a,p,run⟩:=h
 obtain ⟨r,N,b,q,run'⟩:=g
 refine ⟨s+r+1,join M N,(a+1)+b*(a+1)^q,p+(p+1)*q,fun i=>?_⟩
 exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))
end BindTM
namespace UG
inductive Cmd where
 | scan (d:Dir)
 | move (d:Dir)
 | put (b:Bool)
abbrev Code:=List Cmd
abbrev Config(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
abbrev Store:=Tape (Option Bool)
def pc(p r:Code):Fin (p.length+1):=⟨p.length-r.length,by omega⟩
def next{s:ℕ} (q:Fin (s+1)):Fin (s+1):=⟨min (q.val+1) s,by omega⟩
def machine(p:Code):Machine p.length:=fun q a=>
 match p[q.val]? with
 | none=>none
 | some (.move d)=>some (next q,.move d)
 | some (.put b)=>some (next q,.write (some b))
 | some (.scan d)=>
  match a with
  | some _=>some (q,.move d)
  | none=>some (next q,.write none)
def cfg(p r:Code) (t:Store):Config p.length:=⟨pc p r,t⟩
abbrev tick(p:Code) (v:Option (Config p.length)):=v.bind (TM0.step (machine p))
def runs(p:Code) (r:Code) (t:Store) (r':Code) (t':Store) (k:ℕ):Prop:=
 (tick p)^[k] (some (cfg p r t))=some (cfg p r' t')
theorem chain{p r r' r'':Code}{t t' t'':Store}{k j:ℕ}
  (h:runs p r t r' t' k) (h':runs p r' t' r'' t'' j):
  runs p r t r'' t'' (j+k):=by
 unfold runs at*
 rw[Function.iterate_add_apply,h,h']
theorem fetch{p r:Code}{c:Cmd}(h:(c::r)<:+p):
  p[(pc p (c::r)).val]?=some c:=by
 obtain ⟨a,rfl⟩:=h
 have hv:(pc (a++c::r) (c::r)).val=a.length:=by
  simp[pc]
 rw[hv,List.getElem?_append_right (le_refl _)]
 simp
theorem advance{p r:Code}{c:Cmd}(h:(c::r)<:+p):
  next (pc p (c::r))=pc p r:=by
 have ht:=h.length_le
 rw[length_cons] at ht
 apply Fin.ext
 simp only[pc,next,length_cons]
 omega
theorem move{p r:Code}{d:Dir}(h:(Cmd.move d::r)<:+p)(t:Store):
  runs p (.move d::r) t r (t.move d) 1:=by
 change (machine p (pc p (.move d::r)) t.head).map _=_
 simp only[machine,fetch h,advance h]
 rfl
theorem put{p r:Code}{b:Bool}(h:(Cmd.put b::r)<:+p)(t:Store):
  runs p (.put b::r) t r (t.write (some b)) 1:=by
 change (machine p (pc p (.put b::r)) t.head).map _=_
 simp only[machine,fetch h,advance h]
 rfl
theorem scan_more{p r:Code}{d:Dir}(h:(Cmd.scan d::r)<:+p)
  (t:Store) {b:Bool} (ht:t.head=some b):
  runs p (.scan d::r) t (.scan d::r) (t.move d) 1:=by
 change (machine p (pc p (.scan d::r)) t.head).map _=_
 have hm:machine p (pc p (.scan d::r)) t.head=
   some (pc p (.scan d::r),.move d):=by simp only[machine,fetch h,ht]
 rw[hm]
 rfl
theorem scan_empty{p r:Code}{d:Dir}(h:(Cmd.scan d::r)<:+p)
  (t:Store) (ht:t.head=none):runs p (.scan d::r) t r t 1:=by
 change (machine p (pc p (.scan d::r)) t.head).map _=_
 have hm:machine p (pc p (.scan d::r)) t.head=
   some (pc p r,.write t.head):=by simp only[machine,fetch h,ht,advance h]
 rw[hm]
 change some (⟨pc p r,t.write t.head⟩:Config p.length)=_
 rw[Tape.write_self]
 rfl
theorem halt(p:Code) (t:Store):TM0.step (machine p) (cfg p [] t)=none:=by
 simp[TM0.step,machine,cfg,pc]
def right(l r:Word):Store:=Tape.mk₂ (l.map some) (r.map some)
def left(l r:Word):Store:=
 ⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk (r.map some)⟩
theorem turn_left(l r:Word):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
theorem turn_right(l r:Word):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
theorem scan_right{p r:Code}(h:(Cmd.scan .right::r)<:+p)(l x:Word):
  runs p (.scan .right::r) (right l x) r (right (x.reverse++l) []) (x.length+1):=by
 induction x generalizing l with
 | nil=>exact scan_empty h _ rfl
 | cons b x ih=>
  have hs:runs p (.scan .right::r) (right l (b::x)) (.scan .right::r)
    (right (b::l) x) 1:=scan_more h _ (b:=b) rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons]
   using chain hs (ih (b::l))
theorem scan_left{p r:Code}(h:(Cmd.scan .left::r)<:+p)(x rgt:Word):
  runs p (.scan .left::r) (left x rgt) r (left [] (x.reverse++rgt)) (x.length+1):=by
 induction x generalizing rgt with
 | nil=>exact scan_empty h _ rfl
 | cons b x ih=>
  have hs:runs p (.scan .left::r) (left (b::x) rgt) (.scan .left::r)
    (left x (b::rgt)) 1:=scan_more h _ (b:=b) rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons]
   using chain hs (ih (b::rgt))
def emit(d:Dir):Word→Code
 | []=>[]
 | b::xs=>.put b::.move d::emit d xs
theorem emit_right{p r:Code}(x l:Word)(h:(emit .right x++r)<:+p):
  runs p (emit .right x++r) (right l []) r (right (x.reverse++l) []) (2*x.length):=by
 induction x generalizing l with
 | nil=>rfl
 | cons b x ih=>
  have h1:(Cmd.put b::.move .right::(emit .right x++r))<:+p:=h
  have h2:=(List.suffix_cons _ _).trans h1
  have h3:=(List.suffix_cons _ _).trans h2
  have hs:runs p (emit .right (b::x)++r) (right l []) (emit .right x++r)
    (right (b::l) []) (1+1):=chain (put h1 _) (move h2 _)
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.mul_add,Nat.mul_one] using chain hs (ih (b::l) h3)
theorem emit_left{p r:Code}(x rgt:Word)(h:(emit .left x++r)<:+p):
  runs p (emit .left x++r) (left [] rgt) r (left [] (x.reverse++rgt)) (2*x.length):=by
 induction x generalizing rgt with
 | nil=>rfl
 | cons b x ih=>
  have h1:(Cmd.put b::.move .left::(emit .left x++r))<:+p:=h
  have h2:=(List.suffix_cons _ _).trans h1
  have h3:=(List.suffix_cons _ _).trans h2
  have hs:runs p (emit .left (b::x)++r) (left [] rgt) (emit .left x++r)
    (left [] (b::rgt)) (1+1):=chain (put h1 _) (move h2 _)
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.mul_add,Nat.mul_one] using chain hs (ih (b::rgt) h3)
def wrap(a b:Word):Code:=
 .scan .right::(emit .right b++
  (.move .left::.scan .left::(emit .left a.reverse++[.move .right])))
theorem wrap_runs(a b x:Word):
  runs (wrap a b) (wrap a b) (right [] x) [] (right [] (a++x++b))
   (2*x.length+2*a.length+3*b.length+4):=by
 let p:=wrap a b
 let last:Code:=[.move .right]
 let lp:=emit .left a.reverse++last
 let back:Code:=.move .left::.scan .left::lp
 let rp:=emit .right b++back
 have h1:(Cmd.scan .right::rp)<:+p:=⟨[],rfl⟩
 have h2:(emit .right b++back)<:+p:=(List.suffix_cons _ _).trans h1
 have h3:(Cmd.move .left::.scan .left::lp)<:+p:=
  (List.suffix_append _ _).trans h2
 have h4:(Cmd.scan .left::lp)<:+p:=(List.suffix_cons _ _).trans h3
 have h5:(emit .left a.reverse++last)<:+p:=(List.suffix_cons _ _).trans h4
 have h6:(Cmd.move .right::[])<:+p:=(List.suffix_append _ _).trans h5
 have s1:=scan_right h1 [] x
 rw[append_nil] at s1
 have s2:=emit_right b x.reverse h2
 rw[←List.reverse_append] at s2
 have s3:=move h3 (right (x++b).reverse [])
 rw[turn_left] at s3
 have s4:=scan_left h4 (x++b).reverse []
 rw[reverse_reverse,append_nil,length_reverse,length_append] at s4
 have s5:=emit_left a.reverse (x++b) h5
 rw[reverse_reverse,←append_assoc,length_reverse] at s5
 have s6:=move h6 (left [] (a++x++b))
 rw[turn_right] at s6
 have h:=chain (chain (chain (chain (chain s1 s2) s3) s4) s5) s6
 convert h using 1
 ·rfl
 ·omega
end UG
namespace CG
theorem clean_wrap{ι:Type}(x:ι→Word)(a b:Word):
  BindTM.PC x (fun i=>a++x i++b):=by
 let p:=UG.wrap a b
 refine ⟨p.length,UG.machine p,2*a.length+3*b.length+4,1,fun i=>?_⟩
 have h0:UG.cfg p p (UG.right [] (x i))=TM0.init ((x i).map some):=by
  have hz:UG.pc p p=0:=by apply Fin.ext; simp[UG.pc]
  unfold UG.cfg
  rw[hz]
  rfl
 have hr:=UG.wrap_runs a b (x i)
 change UG.runs p p (UG.right [] (x i)) []
  (UG.right [] (a++x i++b)) _ at hr
 unfold UG.runs at hr
 rw[h0] at hr
 refine ⟨_,_,?_,hr,UG.halt p _,rfl⟩
 rw[pow_one,Nat.mul_add,Nat.mul_one]
 have hmul:=Nat.mul_le_mul_right (x i).length (show 2≤2*a.length+3*b.length+4 by omega)
 omega
end CG
namespace Reg
open BindTM
open UG (right left turn_left turn_right)
variable {s:ℕ}
def R(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,right l r⟩
def L(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,left l r⟩
def run(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
theorem chain{M:Machine s}{x y z:Cfg s}{i j:ℕ}
  (f:run M x y i) (g:run M y z j):run M x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
theorem moveL{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (right l r).head=some (q',.move .left)):
  run M (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Cfg s)=_
 rw[turn_left]
 rfl
theorem moveR{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (left l r).head=some (q',.move .right)):
  run M (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Cfg s)=_
 rw[turn_right]
 rfl
def embed(i:ℕ) (q:Fin (s+1)):Fin (i+s+1):=⟨i+q.val,by omega⟩
def seek(i:ℕ) (M:Machine s):Machine (i+s):=fun q a=>
 if h:q.val< i then
  if a=some false then some (⟨q.val+1,by omega⟩,.move .right)
  else some (q,.move .right)
 else (M ⟨q.val-i,by omega⟩ a).map (fun p=>(embed i p.1,p.2))
theorem seek_step(i:ℕ)(M:Machine s)(q:Fin (s+1))(a:Option Bool):
  seek i M (embed i q) a=(M q a).map (fun p=>(embed i p.1,p.2)):=by
 have h:¬(embed i q).val< i:=by simp only[embed]; omega
 simp only[seek,dite_eq_right h]
 have e:(⟨(embed i q).val-i,by simp only[embed]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp only[embed]
  omega
 rw[e]
def cntAt(s i j:ℕ) (h:j≤ i):Fin (i+s+1):=⟨j,by omega⟩
theorem cross(M:Machine s)(i j:ℕ)(hj:j< i)(n:ℕ)(l r:Word):
  run (seek i M) (R (cntAt s i j hj.le) l (field n++r))
   (R (cntAt s i (j+1) hj) ((field n).reverse++l) r) (field n).length:=by
 induction n generalizing l with
 | zero=>
  have hs:seek i M (cntAt s i j hj.le) (some false)=
    some (cntAt s i (j+1) hj,.move .right):=by
   simp[seek,cntAt,hj]
  change (seek i M (cntAt s i j hj.le) (some false)).map _=_
  rw[hs]
  rfl
 | succ n ih=>
  have hs:seek i M (cntAt s i j hj.le) (some true)=
    some (cntAt s i j hj.le,.move .right):=by
   simp[seek,cntAt,hj]
  have h:run (seek i M)
    (R (cntAt s i j hj.le) l (true::(field n++r)))
    (R (cntAt s i j hj.le) (true::l) (field n++r)) 1:=by
   change (seek i M (cntAt s i j hj.le) (some true)).map _=_
   rw[hs]
   rfl
  have he:field (n+1)=true::field n:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,reverse_cons,append_assoc,
   singleton_append,length_cons,Nat.add_comm (field n).length 1]
  exact chain h (ih (true::l))
theorem seek_fields(M:Machine s)(i:ℕ)(xs:List ℕ)(j:ℕ)
  (hj:j+xs.length=i) (l r:Word):
  run (seek i M)
   (R (cntAt s i j (by omega)) l (xs.flatMap field++r))
   (R (embed i (0:Fin (s+1))) ((xs.flatMap field).reverse++l) r)
   (xs.flatMap field).length:=by
 induction xs generalizing j l with
 | nil=>
  simp only[length_nil,Nat.add_zero] at hj
  subst j
  rfl
 | cons n xs ih=>
  rw[length_cons] at hj
  have h₁:=cross M i j (by omega) n l (xs.flatMap field++r)
  have h₂:=ih (j+1) (by omega) ((field n).reverse++l)
  rw[flatMap_cons,append_assoc,List.reverse_append,
   append_assoc,length_append]
  exact chain h₁ h₂
theorem seek_clean(i:ℕ)(M:Machine s)(xs:List ℕ)(hx:xs.length=i)
  (r y:Word) (t k:ℕ) (z:Cfg s)
  (h:run M (R 0 (xs.flatMap field).reverse r) z k)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some))
  (ht:(xs.flatMap field).length+k≤t):
  Clean (seek i M) (xs.flatMap field++r) y t:=by
 have h₀:=seek_fields M i xs 0 (by omega) [] r
 rw[append_nil] at h₀
 have h₁:=sim M (seek i M) (embed i) (by
  intro q a j u hu
  rw[seek_step,hu]
  rfl) _ _ _ h
 have h₂:run (seek i M)
   (R (embed i (0:Fin (s+1))) (xs.flatMap field).reverse r) (liftC (embed i) z) k:=h₁
 refine ⟨_,liftC (embed i) z,ht,chain h₀ h₂,?_,hy⟩
 have hn:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 change (seek i M (embed i z.q) z.Tape.head).map _=none
 rw[seek_step,hn]
 rfl
end Reg
namespace Reg
open BindTM
def carry(b:Bool):Fin 6:=if b then 2 else 1
def relay(b:Bool):Fin 6:=if b then 4 else 3
def push(b:Bool):Machine 5:=fun q a=>
 match q.val with
 | 0=>some (carry b,.move .left)
 | 1=>some (match a with | none=>5 | some d=>relay d,.write (some false))
 | 2=>some (match a with | none=>5 | some d=>relay d,.write (some true))
 | 3=>some (1,.move .left)
 | 4=>some (2,.move .left)
 | _=>none
theorem carry_run(b d:Bool)(l r:Word):
  run (push b) (L (carry d) l r) (R 5 [] (l.reverse++d::r)) (2*l.length+1):=by
 induction l generalizing d r with
 | nil=>cases d <;> rfl
 | cons a l ih=>
  have h:run (push b) (L (carry d) (a::l) r) (L (carry a) l (d::r)) 2:=by
   cases a <;> cases d <;> rfl
  rw[reverse_cons,append_assoc,singleton_append,length_cons,
   show 2*(l.length+1)+1=2+(2*l.length+1) by omega]
  exact chain h (ih a (d::r))
theorem push_run(b:Bool)(p r:Word):
  run (push b) (R 0 p.reverse r) (R 5 [] (p++b::r)) (2*p.length+2):=by
 have h:run (push b) (R 0 p.reverse r) (L (carry b) p.reverse r) 1:=
  moveL _ _ rfl
 have h':=carry_run b b p.reverse r
 rw[reverse_reverse,length_reverse] at h'
 rw[show 2*p.length+2=1+(2*p.length+1) by omega]
 exact chain h h'
def pop(keepZero:Bool):Machine 9:=fun q a=>
 match q.val with
 | 0=>if keepZero && decide (a=some false) then some (9,.move .left)
     else some (1,.move .left)
 | 1=>
  match a with
  | none=>some (5,.move .right)
  | some d=>some (if d then 3 else 2,.move .right)
 | 2=>some (4,.write (some false))
 | 3=>some (4,.write (some true))
 | 4=>some (8,.move .left)
 | 5=>some (6,.write none)
 | 6=>some (7,.move .right)
 | 8=>some (1,.move .left)
 | 9=>if a.isSome then some (9,.move .left) else some (7,.move .right)
 | _=>none
theorem pull(z b:Bool)(l r:Word):
  run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:List (Option Bool)):=
   Quotient.sound (show BlankRel [none] ([]:List (Option Bool)) from Or.inr ⟨1,rfl⟩)
  have h₀:run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1:=moveL _ _ rfl
  have h₁:run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1:=moveR _ _ rfl
  have h₂:run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2:=by
   change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩:Cfg 9)=_
   rw[he]
   rfl
  exact chain (i:=2) (j:=2) (chain (i:=1) (j:=1) h₀ h₁) h₂
 | cons a l ih=>
  have h:run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4:=by
   cases a <;> rfl
  rw[reverse_cons,append_assoc,singleton_append,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih a (a::r))
theorem pop_run(z b:Bool)(p r:Word)(h:z=false∨b=true):
  run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p++r)) (4*p.length+4):=by
 have e:tick (pop z) (some (R 0 p.reverse (b::r)))=
   tick (pop z) (some (R 8 p.reverse (b::r))):=by
  rcases h with rfl | rfl
  ·rfl
  ·cases z <;> rfl
 have hr:=pull z b p.reverse r
 rw[reverse_reverse,length_reverse] at hr
 unfold run at hr ⊢
 rw[Function.iterate_succ_apply] at hr ⊢
 rw[e,hr]
theorem back(l r:Word):
  run (pop true) (L 9 l r) (R 7 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1:=rfl
  rw[reverse_cons,append_assoc,singleton_append,
   length_cons,show l.length+1+1=1+(l.length+1) by omega]
  exact chain h (ih (b::r))
theorem keep_run(p r:Word):
  run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p++false::r)) (p.length+2):=by
 have h:run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1:=
  moveL _ _ rfl
 have h':=back p.reverse (false::r)
 rw[reverse_reverse,length_reverse] at h'
 rw[show p.length+2=1+(p.length+1) by omega]
 exact chain h h'
end Reg
namespace Reg
open BindTM
theorem insert_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (push b)) (xs.flatMap field++r) (xs.flatMap field++b::r)
   (3*((xs.flatMap field++r).length+1)^1):=by
 refine seek_clean i (push b) xs hx r _ _ _ _ (push_run b (xs.flatMap field) r) rfl rfl ?_
 rw[pow_one,length_append]
 omega
theorem delete_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (pop false)) (xs.flatMap field++b::r) (xs.flatMap field++r)
   (5*((xs.flatMap field++b::r).length+1)^1):=by
 refine seek_clean i (pop false) xs hx (b::r) _ _ _ _
  (pop_run false b (xs.flatMap field) r (Or.inl rfl)) rfl rfl ?_
 rw[pow_one,length_append]
 omega
theorem dec_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(m:ℕ)(r:Word):
  Clean (seek i (pop true)) (xs.flatMap field++(field m++r))
   (xs.flatMap field++(field (m-1)++r))
   (5*((xs.flatMap field++(field m++r)).length+1)^1):=by
 rw[pow_one,length_append]
 cases m with
 | zero=>
  refine seek_clean i (pop true) xs hx (false::r) _ _ _ _
   (keep_run (xs.flatMap field) r) rfl rfl ?_
  omega
 | succ m=>
  have he:field (m+1)=true::field m:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,Nat.add_sub_cancel]
  refine seek_clean i (pop true) xs hx (true::(field m++r)) _ _ _ _
   (pop_run true true (xs.flatMap field) (field m++r) (Or.inr rfl)) rfl rfl ?_
  omega
variable {ι:Type}
theorem insAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++r j)
   (fun j=>(xs j).flatMap field++b::r j):=
 ⟨i+5,seek i (push b),3,1,fun j=>insert_clean i (xs j) (hx j) b (r j)⟩
theorem delAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:ι→Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++b j::r j)
   (fun j=>(xs j).flatMap field++r j):=
 ⟨i+9,seek i (pop false),5,1,fun j=>delete_clean i (xs j) (hx j) (b j) (r j)⟩
theorem incr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j+1)++r j)):=by
 simpa only[field,List.replicate_succ,cons_append] using
  insAt i xs hx true (fun j=>field (m j)++r j)
theorem decr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j-1)++r j)):=
 ⟨i+9,seek i (pop true),5,1,fun j=>dec_clean i (xs j) (hx j) (m j) (r j)⟩
end Reg
namespace LoopTM
open BindTM
def loop{s:ℕ} (M:Machine s):Machine (s+1):=fun q a=>
 Fin.cases
  (if a=some true then some ((0:Fin (s+1)).succ,.write a) else none)
  (fun r=>
   match M r a with
   | some (j,u)=>some (j.succ,u)
   | none=>some (0,.write a)) q
def start(s:ℕ) (x:Word):Cfg (s+1):=TM0.init (x.map some)
theorem guard_false{s:ℕ}(M:Machine s)(x:Word)(h:x.head?≠some true):
  TM0.step (loop M) (start s x)=none:=by
 cases x with
 | nil=>rfl
 | cons b x=>
  cases b with
  | false=>rfl
  | true=>exact (h rfl).elim
theorem enter{s:ℕ}(M:Machine s)(x:Word)(h:x.head?=some true):
  tick (loop M) (some (start s x))=
   some (liftC Fin.succ (TM0.init (x.map some):Cfg s)):=by
 cases x with
 | nil=>cases h
 | cons b x=>
  cases b with
  | false=>cases h
  | true=>rfl
theorem same_step{s:ℕ}(M:Machine s) (q a j u)(h:M q a=some (j,u)):
  loop M q.succ a=some (j.succ,u):=by
 simp[loop,h]
theorem return_to_guard{s:ℕ}(M:Machine s)(z:Cfg s)(y:Word)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some)):
  tick (loop M) (some (liftC Fin.succ z))=some (start s y):=by
 have hm:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 have h:loop M z.q.succ z.Tape.head=some (0,.write z.Tape.head):=by
  simp[loop,hm]
 change (loop M z.q.succ z.Tape.head).map _=_
 rw[h]
 change some (⟨0,z.Tape.write z.Tape.head⟩:Cfg (s+1))=_
 rw[Tape.write_self,hy]
 rfl
theorem one_round{s:ℕ}(M:Machine s)(x y:Word)(t:ℕ)
  (go:x.head?=some true) (body:Clean M x y t):
  ∃k,k≤t∧(tick (loop M))^[k+2] (some (start s x))=some (start s y):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=body
 have run:=sim M (loop M) Fin.succ (same_step M) (TM0.init (x.map some)) z k he
 refine ⟨k,hk,?_⟩
 rw[Function.iterate_succ_apply',Function.iterate_succ_apply _ k,
  enter M x go,run,return_to_guard M z y hh hy]
theorem traverse{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  ∃m,m≤∑ i∈Finset.range k,(t i+2)∧
   (tick (loop M))^[m] (some (start s (x 0)))=some (start s (x k)):=by
 induction k with
 | zero=>exact ⟨0,Nat.zero_le _,rfl⟩
 | succ k ih=>
  obtain ⟨m,hm,run⟩:=ih (fun i hi=>go i (by omega)) (fun i hi=>body i (by omega))
  obtain ⟨l,hl,r⟩:=one_round M (x k) (x (k+1)) (t k) (go k (by omega)) (body k (by omega))
  refine ⟨l+2+m,?_,?_⟩
  ·rw[Finset.sum_range_succ]
   omega
  ·rw[Function.iterate_add_apply,run,r]
theorem trajectory_sum{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  Clean (loop M) (x 0) (x k) (∑ i∈Finset.range k,(t i+2)):=by
 obtain ⟨m,hm,run⟩:=traverse M x t k go body
 exact ⟨m,start s (x k),hm,run,guard_false M (x k) stop,rfl⟩
theorem trajectory{s:ℕ}(M:Machine s)(x:ℕ→Word)(k t:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) t):
  Clean (loop M) (x 0) (x k) (k*(t+2)):=by
 simpa only[Finset.sum_const,Finset.card_range,smul_eq_mul]
  using trajectory_sum M x (fun _=>t) k go stop body
theorem monoC{s:ℕ}{M:Machine s}{x y:Word}{t t':ℕ}
  (h:Clean M x y t) (ht:t≤t'):Clean M x y t':=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=h
 exact ⟨k,z,le_trans hk ht,he,hh,hy⟩
theorem poly_trajectory{ι:Type}{s:ℕ}(M:Machine s)(x:ι→ℕ→Word)
  (k:ι→ℕ) (c d a p:ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∀i,k i≤c*((x i 0).length+1)^d)
  (body:∀i,∀j<k i,Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 refine ⟨s+1,loop M,c*(a+2),d+p,fun i=>?_⟩
 apply monoC (trajectory M (x i) (k i) _ (go i) (stop i) (body i))
 let n:=(x i 0).length+1
 have hp:1≤n^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 have ht:a*n^p+2≤(a+2)*n^p:=by rw[Nat.add_mul]; omega
 calc
  _≤c*n^d*((a+2)*n^p):=Nat.mul_le_mul (count i) ht
  _=c*(a+2)*n^(d+p):=by rw[pow_add]; ring
abbrev Edge{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2<k e.1}
theorem iteratePC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1))):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 obtain ⟨c,d,hcount⟩:=count
 obtain ⟨b,q,hwidth⟩:=width
 obtain ⟨s,M,a,p,hrun⟩:=body
 apply poly_trajectory M x k c d (a*b^p) (q*p) go stop hcount
 intro i j hj
 apply monoC (hrun ⟨(i,j),hj⟩)
 calc
  _≤a*(b*((x i 0).length+1)^q)^p:=
   Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hwidth i j hj) p)
  _=a*b^p*((x i 0).length+1)^(q*p):=by rw[mul_pow,pow_mul,mul_assoc]
end LoopTM
namespace CondTM
open BindTM
def yes{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+2+1):=⟨1+q.val,by omega⟩
def no(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+2+1):=⟨s+2+q.val,by omega⟩
def branch{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+2):=fun q a=>
 if ha:q.val=0 then
  if a=some true then some (yes r (0:Fin (s+1)),.write a)
  else some (no s (0:Fin (r+1)),.write a)
 else if hb:q.val<s+2 then
  (M ⟨q.val-1,by omega⟩ a).map (fun u=>(yes r u.1,u.2))
 else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u=>(no s u.1,u.2))
theorem on_yes{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (s+1))(a:Option Bool):
  branch M N (yes r q) a=(M q a).map (fun u=>(yes r u.1,u.2)):=by
 have ha:(yes r q).val≠0:=by simp only[yes]; omega
 have hb:(yes r q).val<s+2:=by simp only[yes]; omega
 simp only[branch,dite_eq_right ha,dite_eq_left hb]
 have hq:(⟨(yes r q).val-1,by simp only[yes]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp[yes]
 rw[hq]
theorem on_no{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1))(a:Option Bool):
  branch M N (no s q) a=(N q a).map (fun u=>(no s u.1,u.2)):=by
 have ha:(no s q).val≠0:=by simp only[no]; omega
 have hb:¬(no s q).val<s+2:=by simp only[no]; omega
 simp only[branch,dite_eq_right ha,dite_eq_right hb]
 have hq:(⟨(no s q).val-(s+2),by simp only[no]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp[no]
 rw[hq]
theorem dispatch{s n:ℕ}(M:Machine s)(P:Machine n)(f:Fin (s+1)→Fin (n+1))
  (x y:Word) (t:ℕ)
  (start:P 0 (Tape.mk₁ (x.map some)).head=
   some (f 0,.write (Tape.mk₁ (x.map some)).head))
  (next:∀q a,P (f q) a=(M q a).map (fun u=>(f u.1,u.2)))
  (run:Clean M x y t):Clean P x y (t+1):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=run
 have h0:tick P (some (TM0.init (x.map some)))=
   some (liftC f (TM0.init (x.map some):Cfg s)):=by
  change (P 0 (Tape.mk₁ (x.map some)).head).map _=_
  rw[start]
  change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩:Cfg n)=_
  rw[Tape.write_self]
  rfl
 have h1:=sim M P f (by
  intro q c j u h
  rw[next,h]
  rfl) (TM0.init (x.map some)) z k he
 refine ⟨k+1,liftC f z,by omega,?_,?_,hy⟩
 ·rw[Function.iterate_succ_apply,h0,h1]
 ·have hz:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  change (P (f z.q) z.Tape.head).map _=none
  rw[next,hz]
  rfl
theorem pad_time(n a b p q:ℕ)(hab:a≤b)(hpq:p≤q):
  a*(n+1)^p+1≤(b+1)*(n+1)^q:=by
 have h1:=Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos n) hpq)
 have h2:=Nat.one_le_pow q (n+1) (Nat.succ_pos n)
 rw[Nat.add_mul,one_mul]
 exact Nat.add_le_add h1 h2
theorem by_head{ι:Type}(x y:ι→Word)
  (ht:PC (fun i:{i // (x i).head?=some true}=>x i.val) (fun i=>y i.val))
  (hf:PC (fun i:{i // (x i).head?≠some true}=>x i.val) (fun i=>y i.val)):
  PC x y:=by
 obtain ⟨s,M,a,p,yesRun⟩:=ht
 obtain ⟨r,N,b,q,noRun⟩:=hf
 refine ⟨s+r+2,branch M N,a+b+1,p+q,fun i=>?_⟩
 by_cases h:(x i).head?=some true
 ·apply LoopTM.monoC _ (pad_time (x i).length a (a+b) p (p+q)
   (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  apply dispatch M (branch M N) (yes r) _ _ _ _ (on_yes M N) (yesRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head=some true:=by
   generalize x i=w at*
   cases w with
   | nil=>cases h
   | cons bit w=>exact h
  rw[he]
  rfl
 ·apply LoopTM.monoC _ (pad_time (x i).length b (a+b) q (p+q)
   (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  apply dispatch N (branch M N) (no s) _ _ _ _ (on_no M N) (noRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head≠some true:=by
   generalize x i=w at*
   cases w with
   | nil=>exact h
   | cons bit w=>exact h
  simp only[branch,Fin.val_zero,dite_eq_left (rfl:(0:ℕ)=0),ite_eq_right he]
def strip:Machine 2:=fun q _=>
 match q.val with
 | 0=>some (1,.write none)
 | 1=>some (2,.move .right)
 | _=>none
theorem remove_flag{ι:Type}(b:ι→Bool)(x:ι→Word):
  PC (fun i=>b i::x i) x:=by
 refine ⟨2,strip,2,0,fun i=>?_⟩
 let z:Cfg 2:=⟨2,Tape.mk₂ [none] ((x i).map some)⟩
 refine ⟨2,z,by simp,rfl,rfl,?_⟩
 have hb:ListBlank.mk ([none]:List (Option Bool))=ListBlank.mk []:=
  ListBlank.cons_head_tail (ListBlank.mk [])
 change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk ((x i).map some))=_
 rw[hb]
 rfl
theorem restrict{ι κ:Type}{x y:ι→Word}(h:PC x y)(f:κ→ι):
  PC (fun i=>x (f i)) (fun i=>y (f i)):=by
 obtain ⟨s,M,c,p,run⟩:=h
 exact ⟨s,M,c,p,fun i=>run (f i)⟩
end CondTM
namespace LoopTM
open BindTM CondTM
abbrev Reach{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2≤k e.1}
theorem guardPC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)(guard:ι→ℕ→Bool)
  (go:∀i,∀j<k i,guard i j=true) (stop:∀i,guard i (k i)=false)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1)))
  (checker:PC (fun e:Reach k=>x e.val.1 e.val.2)
    (fun e=>guard e.val.1 e.val.2::x e.val.1 e.val.2)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 let y (i:ι) (j:ℕ):Word:=guard i j::x i j
 have init:PC (fun i=>x i 0) (fun i=>y i 0):=
  CondTM.restrict checker (fun i=>⟨(i,0),Nat.zero_le _⟩)
 have iter:PC (fun e:Edge k=>y e.val.1 e.val.2)
   (fun e=>y e.val.1 (e.val.2+1)):=
  seqC
   (remove_flag (fun e:Edge k=>guard e.val.1 e.val.2) (fun e=>x e.val.1 e.val.2))
   (seqC body (CondTM.restrict checker
    (fun e:Edge k=>⟨(e.val.1,e.val.2+1),e.property⟩)))
 have done:PC (fun i=>y i (k i)) (fun i=>x i (k i)):=
  remove_flag (fun i=>guard i (k i)) (fun i=>x i (k i))
 refine seqC init (seqC ?_ done)
 apply iteratePC y k _ _ _ _ iter
 ·intro i j hj
  simp[y,go i j hj]
 ·intro i
  simp[y,stop i]
 ·obtain ⟨c,d,hc⟩:=count
  refine ⟨c,d,fun i=>le_trans (hc i) ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)
 ·obtain ⟨b,q,hb⟩:=width
  refine ⟨b+1,q,fun i j hj=>?_⟩
  rw[show (y i j).length=(x i j).length+1 from rfl]
  exact le_trans (Nat.succ_le_succ (hb i j hj))
   (le_trans (pad_time _ b b q q le_rfl le_rfl)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)))
end LoopTM
namespace CondTM
open BindTM Reg
def remember(b:Bool):Fin 4:=if b then 2 else 1
def readback:Machine 3:=fun q a=>
 match q.val with
 | 0=>some (remember (a.getD false),.move .left)
 | 1=>if a.isSome then some (1,.move .left) else some (3,.write (some false))
 | 2=>if a.isSome then some (2,.move .left) else some (3,.write (some true))
 | _=>none
theorem remember_left(b:Bool)(l r:Word):
  run readback (L (remember b) l r) (R 3 [] (b::(l.reverse++r))) (l.length+1):=by
 induction l generalizing r with
 | nil=>cases b <;> rfl
 | cons v l ih=>
  have h:run readback (L (remember b) (v::l) r) (L (remember b) l (v::r)) 1:=by
   cases b <;> rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using Reg.chain h (ih (v::r))
theorem readback_run(l r:Word):
  run readback (R 0 l.reverse r) (R 3 [] (r.headD false::(l++r))) (l.length+2):=by
 have h:run readback (R 0 l.reverse r) (L (remember (r.headD false)) l.reverse r) 1:=by
  apply Reg.moveL
  cases r <;> rfl
 have g:=remember_left (r.headD false) l.reverse r
 rw[reverse_reverse,length_reverse] at g
 rw[show l.length+2=1+(l.length+1) by omega]
 exact Reg.chain h g
theorem peek{ι:Type}(k:ℕ)(l:ι→List ℕ)(rest:ι→Word)
  (hlen:∀i,(l i).length=k):
  PC (fun i=>(l i).flatMap field++rest i)
   (fun i=>(rest i).headD false::((l i).flatMap field++rest i)):=by
 refine ⟨k+3,seek k readback,2,1,fun i=>?_⟩
 apply seek_clean k readback (l i) (hlen i) (rest i) _ _ _ _
  (readback_run ((l i).flatMap field) (rest i)) rfl rfl
 rw[length_append,pow_one]
 omega
end CondTM
namespace Reg
open BindTM LoopTM
variable {ι:Type}
def layout(p:Word) (a b c:ℕ) (r:Word):Word:=
 field a++(field b++(p++(field c++r)))
theorem drain_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (a j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j+1) (a j+1) (c j-1) (r j)):=by
 have h₀:=decr (i+2) (fun j=>a j::a j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=incr 1 (fun j=>[a j]) (fun _=>rfl) a
  (fun j=>(xs j).flatMap field++(field (c j-1)++r j))
 have h₂:=incr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (a j+1)++((xs j).flatMap field++(field (c j-1)++r j)))
 simp only[flatMap_cons,flatMap_nil,append_nil,nil_append,
  append_assoc] at h₀ h₁ h₂
 exact seqC (seqC h₀ h₁) h₂
theorem refill_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a b c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (b j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j-1) (b j) (c j+1) (r j)):=by
 have h₀:=incr (i+2) (fun j=>a j::b j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=decr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (b j)++((xs j).flatMap field++(field (c j+1)++r j)))
 simp only[flatMap_cons,flatMap_nil,nil_append,append_assoc] at h₀ h₁
 exact seqC h₀ h₁
def drain(p r:Word) (m j:ℕ):Word:=layout p j j (m-j) r
def refill(p r:Word) (m j:ℕ):Word:=layout p (m-j) m j r
theorem drain_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[drain,Nat.sub_sub] using
  drain_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>e.val.2) (fun e=>m e.val.1-e.val.2) (fun e=>r e.val.1)
theorem refill_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[refill,Nat.sub_sub] using
  refill_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>m e.val.1-e.val.2) (fun e=>m e.val.1) (fun e=>e.val.2) (fun e=>r e.val.1)
theorem posFld(n:ℕ)(hn:0<n)(r:Word):
  (field n++r).head?=some true:=by
 cases n with
 | zero=>omega
 | succ n=>rw[field,List.replicate_succ]; rfl
theorem restore(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j))
   (fun j=>layout ((xs j).flatMap field) 0 (m j) (m j) (r j)):=by
 have h:PC
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine iteratePC (fun j=>refill ((xs j).flatMap field) (r j) (m j)) m
   ?_ ?_ ?_ ?_ (refill_body i xs hx m r)
  ·intro j t ht
   exact posFld (m j-t) (by omega) _
  ·intro j
   simp only[refill,layout,Nat.sub_self]
   exact fun h=>Bool.false_ne_true (Option.some.inj h)
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
 simpa only[refill,Nat.sub_zero,Nat.sub_self] using h
end Reg
namespace Reg
open BindTM LoopTM
variable {ι:Type}
theorem duplicate(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j))
   (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j)):=by
 let guard (j:ι) (t:ℕ):=(field (m j-t)++r j).headD false
 have h:PC
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine guardPC (fun j=>drain ((xs j).flatMap field) (r j) (m j)) m guard
   ?_ ?_ ?_ ?_ (drain_body i xs hx m r) ?_
  ·intro j t ht
   have hp:=posFld (m j-t) (by omega) (r j)
   unfold guard
   revert hp
   cases (field (m j-t)++r j) <;> simp
  ·intro j
   simp only[guard,Nat.sub_self]
   rfl
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨2,1,fun j t ht=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,pow_one]
   omega
  ·simpa only[drain,layout,guard,flatMap_cons,append_assoc] using
    CondTM.peek (i+2) (fun e:Reach m=>e.val.2::e.val.2::xs e.val.1)
     (fun e=>field (m e.val.1-e.val.2)++r e.val.1)
     (by intro e; simp[hx])
 simpa only[drain,Nat.sub_zero,Nat.sub_self] using h
theorem copy(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>field (m j)++((xs j).flatMap field++(field (m j)++r j))):=by
 let x (j:ι):=(xs j).flatMap field++(field (m j)++r j)
 have setup:PC x (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j)):=
  seqC (insAt 0 (fun _=>[]) (fun _=>rfl) false x)
   (insAt 0 (fun _=>[]) (fun _=>rfl) false (fun j=>false::x j))
 have finish:=CondTM.remove_flag (fun _=>false) (fun j=>field (m j)++x j)
 exact seqC setup (seqC (duplicate i xs hx m r)
  (seqC (restore i xs hx m r) finish))
end Reg
namespace Lang
open BindTM
variable {ι:Type}
def enc(v:Env) (w:Word):Word:=v.flatMap field++w
structure Frame(v r:ι→Env)(d:ℕ):Prop where
 size:∀i,(r i).length=d
 lookup:∀j,∃k:ℕ,∀i,read j (v i)=read k (r i)
 width:∀i,((v i).flatMap field).length≤((r i).flatMap field).length
def Eval(f:Env→ℕ):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>field (f (v i))++enc (r i) (w i))
def Writes(g:Env→Word):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>enc (r i) (g (v i)++w i))
theorem Frame.pre{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame v (fun i=>m i::r i) (d+1):=by
 refine ⟨fun i=>by simp[h.size],fun j=>?_,fun i=>?_⟩
 ·obtain ⟨k,hk⟩:=h.lookup j
  exact ⟨k+1,hk⟩
 ·simp only[flatMap_cons,length_append]
  exact (h.width i).trans (Nat.le_add_left _ _)
theorem Frame.extend{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame (fun i=>m i::v i) (fun i=>m i::r i) (d+1):=by
 refine ⟨(h.pre m).size,fun j=>?_,fun i=>?_⟩
 ·cases j with
  | zero=>exact ⟨0,fun i=>rfl⟩
  | succ j=>exact (h.pre m).lookup j
 ·simp only[flatMap_cons,length_append]
  exact Nat.add_le_add_left (h.width i) _
theorem Frame.pull{v r:ι→Env} {d}(h:Frame v r d){J:Type}(p:J→ι):
  Frame (v∘p) (r∘p) d:=by
 refine ⟨fun j=>h.size (p j),fun i=>?_,fun j=>h.width (p j)⟩
 obtain ⟨k,hk⟩:=h.lookup i
 exact ⟨k,fun j=>hk (p j)⟩
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
theorem markLen(m:ℕ):(field m).length=m+1:=by simp[field]
theorem pushConst(n:ℕ)(w:ι→Word):
  PC w (fun i=>field n++w i):=by
 simpa only[append_nil] using CG.clean_wrap w (field n) []
theorem down1(n:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (n i)++w i) (fun i=>field (n i-1)++w i):=
 Reg.decr 0 (fun _=>[]) (fun _=>rfl) n w
theorem countDn(k:ι→ℕ)(r:ι→ℕ→Word)
  (width:∃b q:ℕ,∀i,∀j<k i,(r i j).length≤b*(k i+(r i 0).length+1)^q)
  (step:PC (fun e:Edge k=>field (k e.val.1-e.val.2)++r e.val.1 e.val.2)
    (fun e=>field (k e.val.1-e.val.2)++r e.val.1 (e.val.2+1))):
  PC (fun i=>field (k i)++r i 0) (fun i=>r i (k i)):=by
 let x:=fun i j=>field (k i-j)++r i j
 have run:PC (fun i=>x i 0) (fun i=>x i (k i)):=by
  apply iteratePC x k
  ·intro i j hj
   have e:k i-j=(k i-(j+1))+1:=by omega
   simp[x,e,field,List.replicate_succ]
  ·intro i
   simp[x,field]
  ·refine ⟨1,1,fun i=>?_⟩
   simp only[x,length_append,markLen,pow_one,one_mul]
   omega
  ·obtain ⟨b,q,h⟩:=width
   refine ⟨b+1,max q 1,fun i j hj=>?_⟩
   simp only[x,length_append,markLen,Nat.sub_zero]
   have pos:1≤k i+1+(r i 0).length+1:=by omega
   have h1:=Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left (show k i+(r i 0).length+1≤k i+1+(r i 0).length+1 by omega) q)
   have h2:=Nat.mul_le_mul_left b (Nat.pow_le_pow_right pos (le_max_left q 1))
   have h3:=Nat.pow_le_pow_right pos (le_max_right q 1)
   rw[pow_one] at h3
   rw[Nat.add_mul,one_mul]
   have h4:=h i j hj
   omega
  ·simpa only[x,Nat.sub_sub] using (seqC step
    (down1 (fun e:Edge k=>k e.val.1-e.val.2)
     (fun e=>r e.val.1 (e.val.2+1))))
 simp only[x,Nat.sub_self,Nat.sub_zero] at run
 exact seqC run (Reg.delAt 0 (fun _=>[]) (fun _=>rfl)
  (fun _=>false) (fun i=>r i (k i)))
theorem ignoreStep(x:ι→Word):PC x x:=by
 simpa using CG.clean_wrap x [] []
theorem wipe(k:ι→ℕ) (x:ι→Word):PC (fun i=>field (k i)++x i) x:=by
 apply countDn k (fun i _=>x i)
 ·exact ⟨1,1,fun i j _=>by rw[pow_one,one_mul];omega⟩
 ·exact ignoreStep _
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
theorem loadReg(j:ℕ):Eval (read j):=by
 intro ι v r d h w
 obtain ⟨k,hk⟩:=h.lookup j
 simp only[hk]
 by_cases p:k<d
 ·have lt (i:ι):k<(r i).length:=by rw[h.size]; exact p
  have len (i:ι):((r i).take k).length=k:=by
   rw[List.length_take,min_eq_left (lt i).le]
  have e (i:ι):enc (r i) (w i)=
    ((r i).take k).flatMap field++
     (field (read k (r i))++enc ((r i).drop (k+1)) (w i)):=by
   have e':=List.take_append_drop k (r i)
   rw[List.drop_eq_getElem_cons (lt i)] at e'
   have E:=congrArg (fun t=>enc t (w i)) e'.symm
   simpa only[enc,List.flatMap_append,flatMap_cons,append_assoc,read,
    List.getElem?_eq_getElem (lt i),Option.getD_some] using E
  simp only[e]
  exact Reg.copy k (fun i=>(r i).take k) len (fun i=>read k (r i))
   (fun i=>enc ((r i).drop (k+1)) (w i))
 ·have e (i:ι):read k (r i)=0:=by
   have l:(r i).length≤k:=by rw[h.size];omega
   simp[read,List.getElem?_eq_none l]
  simp only[e]
  exact pushConst 0 _
theorem sumPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i+b i)++w i):=by
 apply countDn b (fun i j=>field (a i+j)++w i)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.add_assoc] using
   Reg.incr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1+e.val.2) (fun e=>w e.val.1)
theorem diffPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i-b i)++w i):=by
 apply countDn b (fun i j=>field (a i-j)++w i)
 ·refine ⟨1,1,fun i j _=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.sub_sub] using
   Reg.decr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1-e.val.2) (fun e=>w e.val.1)
theorem Eval.bin{f g}(h:Eval f)(q:Eval g)(op:ℕ→ℕ→ℕ)
  (two:∀{J:Type} (a b:J→ℕ) (w:J→Word),
   PC (fun i=>field (b i)++(field (a i)++w i))
    (fun i=>field (op (a i) (b i))++w i)):
  Eval (fun v=>op (f v) (g v)):=by
 intro ι v r d t w
 let a:=fun i=>f (v i)
 let b:=fun i=>g (v i)
 have hq:=q (t.pre a) w
 simp only[enc,flatMap_cons,append_assoc] at hq
 exact seqC (seqC (h t w) hq) (two a b (fun i=>enc (r i) (w i)))
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem accumulate(a t z:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (t i)++(field (a i)++(field (z i)++w i)))
   (fun i=>field (t i)++(field (a i)++(field (z i+a i)++w i))):=by
 let r:=fun i j=>field (t i)++(field (a i)++(field (z i+j)++w i))
 have duplicate:PC (fun i=>r i 0) (fun i=>field (a i)++r i 0):=by
  simpa only[r,Nat.add_zero,flatMap_cons,flatMap_nil,append_nil] using
   Reg.copy 1 (fun i=>[t i]) (fun _=>rfl) a (fun i=>field (z i)++w i)
 refine seqC duplicate (countDn a r ?_ ?_)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[r,flatMap_cons,flatMap_nil,append_nil,append_assoc,
   Nat.add_assoc] using
   Reg.incr 3 (fun e:Edge a=>
    [a e.val.1-e.val.2,t e.val.1,a e.val.1]) (fun _=>rfl)
    (fun e=>z e.val.1+e.val.2) (fun e=>w e.val.1)
theorem product(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i*b i)++w i):=by
 let r:=fun i j=>field (a i)++(field (a i*j)++w i)
 have setup:PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (b i)++r i 0):=by
  simpa only[r,Nat.mul_zero,show field 0=[false] from rfl,cons_append,nil_append,
   flatMap_cons,flatMap_nil,append_nil,
   append_assoc] using
   Reg.insAt 2 (fun i=>[b i,a i]) (fun _=>rfl) false w
 refine seqC setup (seqC (countDn b r ?_ ?_)
  (wipe a (fun i=>field (a i*b i)++w i)))
 ·refine ⟨2,2,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,Nat.mul_zero]
  let N:=b i+(a i+1+(0+1+(w i).length))+1
  have bound:a i*j≤N^2:=by
   rw[pow_two]
   exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
  have linear:N≤N^2:=Nat.le_self_pow (by decide) _
  unfold N at bound linear
  omega
 ·simpa only[r,Nat.mul_succ] using
   accumulate (fun e:Edge b=>a e.val.1) (fun e=>b e.val.1-e.val.2)
    (fun e=>a e.val.1*e.val.2) (fun e=>w e.val.1)
end Lang
namespace Lang
open BindTM LoopTM
private theorem enc_cons(m:ℕ)(r:Env)(w:Word):
  enc (m::r) w=field m++enc r w:=by
 simp only[enc,flatMap_cons,append_assoc]
theorem write_field{f:Env→ℕ} (ev:Eval f):Writes (fun v=>field (f v)):=by
 intro ι v r d h w
 let k:=fun i=>f (v i)
 let x:=fun i (j:ℕ)=>enc (r i) (field j++w i)
 have zero:PC (fun i=>field (k i)++enc (r i) (w i))
   (fun i=>field (k i)++x i 0):=by
  have e:=Reg.insAt (d+1) (fun i=>k i::r i)
   (fun i=>by simp[h.size]) false w
  simpa only[x,enc,flatMap_cons,append_assoc,
   show field 0=[false] from rfl,singleton_append] using e
 have width:∃b q:ℕ,∀i,∀j<k i,
   (x i j).length≤b*(k i+(x i 0).length+1)^q:=by
  refine ⟨1,1,fun i j hj=>?_⟩
  simp only[x,enc,length_append,markLen,pow_one,one_mul]
  omega
 have step:PC
   (fun e:Edge k=>field (k e.val.1-e.val.2)++x e.val.1 e.val.2)
   (fun e=>field (k e.val.1-e.val.2)++x e.val.1 (e.val.2+1)):=by
  have inc:=Reg.incr (d+1)
   (fun e:Edge k=>(k e.val.1-e.val.2)::r e.val.1)
   (fun e=>by simp[h.size]) (fun e=>e.val.2) (fun e=>w e.val.1)
  simpa only[x,enc,flatMap_cons,append_assoc] using inc
 exact seqC (ev h w) (seqC zero (countDn k x width step))
theorem Print.writes{g} (hg:Print g) (numbers:∀f,Num f→Eval f):Writes g:=by
 induction hg with
 | fieldOf hf=>exact write_field (numbers _ hf)
 | nil=>
  intro ι v r d h w
  exact ignoreStep _
 | @append f g _ _ left right=>
  intro ι v r d h w
  simpa only[append_assoc] using
   seqC (right h w) (left h (fun i=>g (v i)++w i))
end Lang
namespace Lang
open BindTM
theorem evaluate(f:Env→ℕ) (hf:Num f):Eval f:=by
 induction hf with
 | const n=>intro ι v r d h w; exact pushConst n _
 | var j=>exact loadReg j
 | add _ _ a b=>exact a.bin b Nat.add sumPair
 | sub _ _ a b=>exact a.bin b Nat.sub diffPair
 | mul _ _ a b=>exact a.bin b Nat.mul product
end Lang
namespace Gap
open BindTM
def gap(u:Word) (m:ℕ) (w:Word):List (Option Bool):=
 u.map some++List.replicate m none++w.map some
def Run{s:ℕ} (M:Machine s) (a b:List (Option Bool)) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:BindTM.Cfg s),k≤t∧(BindTM.tick M)^[k] (some (TM0.init a))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ b
end Gap
namespace Gap
open BindTM LoopTM
variable {ι:Type}
theorem append_flag(b:ι→Bool)(x:ι→Word)(f:Bool→Word):
  PC (fun i=>b i::x i) (fun i=>x i++f (b i)):=by
 refine CondTM.by_head _ _ ?_ ?_
 ·let J:={i // (b i::x i).head?=some true}
  have hb (e:J):b e.val=true:=Option.some.inj e.property
  simp only[hb]
  exact seqC (CondTM.remove_flag (fun _=>true) (fun e:J=>x e.val))
   (CG.clean_wrap _ [] (f true))
 ·let J:={i // (b i::x i).head?≠some true}
  have hb (e:J):b e.val=false:=Bool.eq_false_iff.mpr fun he=>
   e.property (congrArg some he)
  simp only[hb]
  exact seqC (CondTM.remove_flag (fun _=>false) (fun e:J=>x e.val))
   (CG.clean_wrap _ [] (f false))
theorem walk_step(k:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=k)
  (b:ι→Bool) (r:ι→Word) (f:Bool→Word):
  PC (fun i=>(l i).flatMap field++b i::r i)
   (fun i=>(l i).flatMap field++(r i++f (b i))):=by
 have hp:=CondTM.peek k l (fun i=>b i::r i) hl
 have ha:=append_flag b (fun i=>(l i).flatMap field++b i::r i) f
 simp only[append_assoc,cons_append] at ha
 exact seqC hp (seqC ha
  (Reg.delAt k l hl b (fun i=>r i++f (b i))))
theorem walk(k:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=k)
  (x w:ι→Word) (f:Bool→Word):
  PC (fun i=>field (x i).length++((l i).flatMap field++(x i++w i)))
   (fun i=>(l i).flatMap field++(w i++(x i).flatMap f)):=by
 let n (i:ι):=(x i).length
 let tape (i:ι) (j:ℕ):=
  (l i).flatMap field++((x i).drop j++(w i++((x i).take j).flatMap f))
 have width:∃b q:ℕ,∀i,∀j<n i,(tape i j).length≤b*(n i+(tape i 0).length+1)^q:=by
  let B:=(f true).length+(f false).length
  have bound (s:Word):(s.flatMap f).length≤B*s.length:=by
   induction s with
   | nil=>simp
   | cons b s ih=>
    rw[flatMap_cons,length_append,length_cons,Nat.mul_succ]
    have:(f b).length≤B:=by cases b <;> unfold B <;> omega
    omega
  refine ⟨B+1,1,fun i j hj=>?_⟩
  have hb:=(bound ((x i).take j)).trans
   (Nat.mul_le_mul_left B (show ((x i).take j).length≤n i+(tape i 0).length+1 by
    rw[List.length_take]; omega))
  rw[pow_one,Nat.add_mul,one_mul]
  simp only[tape,n,List.drop_zero,List.take_zero,flatMap_nil,append_nil,
   length_append,List.length_drop] at hb ⊢
  omega
 have step:PC (fun e:Edge n=>field (n e.val.1-e.val.2)++tape e.val.1 e.val.2)
   (fun e=>field (n e.val.1-e.val.2)++tape e.val.1 (e.val.2+1)):=by
  let bit (e:Edge n):=(x e.val.1)[e.val.2]'e.property
  have hd (e:Edge n):(x e.val.1).drop e.val.2=
    bit e::(x e.val.1).drop (e.val.2+1):=
   List.drop_eq_getElem_cons e.property
  have ht (e:Edge n):(x e.val.1).take (e.val.2+1)=
    (x e.val.1).take e.val.2++[bit e]:=
   List.take_succ_eq_append_getElem e.property
  have h:=walk_step (k+1)
   (fun e:Edge n=>(n e.val.1-e.val.2)::l e.val.1)
   (fun e=>by simp[hl]) bit
   (fun e=>(x e.val.1).drop (e.val.2+1)++
    (w e.val.1++((x e.val.1).take e.val.2).flatMap f)) f
  simpa only[tape,hd,ht,List.flatMap_append,flatMap_cons,flatMap_nil,
   append_nil,append_assoc,cons_append] using h
 simpa only[tape,n,List.drop_zero,List.take_zero,flatMap_nil,append_nil,
  List.drop_length,List.take_length,nil_append] using Lang.countDn n tape width step
end Gap
namespace Gap
open BindTM Lang
variable {ι:Type}
theorem wipe_regs(d:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=d)(w:ι→Word):
  PC (fun i=>enc (l i) (w i)) w:=by
 induction d generalizing l with
 | zero=>
  have he (i:ι):l i=[]:=List.length_eq_zero_iff.mp (hl i)
  simp only[he,enc,flatMap_nil,nil_append]
  exact ignoreStep w
 | succ d ih=>
  have he (i:ι):enc (l i) (w i)=
    field ((l i).headD 0)++enc (l i).tail (w i):=by
   have hs:=hl i
   cases h:l i with
   | nil=>simp[h] at hs
   | cons a r=>simp[enc]
  simp only[he]
  exact seqC (wipe (fun i=>(l i).headD 0) (fun i=>enc (l i).tail (w i)))
   (ih (fun i=>(l i).tail) (fun i=>by simp[hl]))
theorem print_regs(fs:List (Env→ℕ))(h:∀f∈fs,Num f):
  Print (fun v=>(fs.map (fun f=>f v)).flatMap field):=by
 induction fs with
 | nil=>exact Print.nil
 | cons f fs ih=>
  exact (Print.fieldOf (h f List.mem_cons_self)).append
   (ih (fun g hg=>h g (List.mem_cons_of_mem _ hg)))
theorem regs(d:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=d)(w:ι→Word)
  (fs:List (Env→ℕ)) (h:∀f∈fs,Num f):
  PC (fun i=>enc (l i) (w i))
   (fun i=>enc (fs.map (fun f=>f (l i))) (w i)):=by
 have frame:Frame l l d:=⟨hl,fun j=>⟨j,fun _=>rfl⟩,fun _=>le_rfl⟩
 have hw:=wipe_regs d l hl (fun i=>enc (fs.map (fun f:Env→ℕ=>f (l i))) (w i))
 exact seqC ((print_regs fs h).writes evaluate frame w) hw
end Gap
namespace Gap.Dup
open Reg (chain)
abbrev State:=Fin 34
abbrev Config:=TM0.Cfg (Option Bool) State
abbrev Strip:=List (Option Bool)
def tag(b:Bool) (q₀ q₁:State):State:=if b then q₁ else q₀
def M:Machine 33:=fun q a=>
 match q.val with
 | 0=>some (1,.move .left)
 | 1=>some (2,.move .left)
 | 2=>some (3,.write (some false))
 | 3=>some (4,.move .right)
 | 4=>some (5,.move .right)
 | 5=>
  match a with
  | none=>some (20,.move .right)
  | some b=>some (tag b 6 7,.write none)
 | 6=>some (8,.move .left)
 | 7=>some (9,.move .left)
 | 8=>some (10,.write (some false))
 | 9=>some (11,.write (some true))
 | 10=>if a.isSome then some (10,.move .left) else some (12,.write (some true))
 | 11=>if a.isSome then some (11,.move .left) else some (13,.write (some true))
 | 12=>if a.isSome then some (12,.move .right) else some (14,.move .right)
 | 13=>if a.isSome then some (13,.move .right) else some (15,.move .right)
 | 14=>if a.isSome then some (14,.move .right) else some (16,.move .right)
 | 15=>if a.isSome then some (15,.move .right) else some (17,.move .right)
 | 16=>if a.isSome then some (16,.move .right) else some (18,.write (some false))
 | 17=>if a.isSome then some (17,.move .right) else some (18,.write (some true))
 | 18=>if a.isSome then some (18,.move .left) else some (19,.move .left)
 | 19=>if a.isSome then some (19,.move .left) else some (5,.move .right)
 | 20=>
  match a with
  | none=>some (30,.move .left)
  | some b=>some (tag b 21 22,.write none)
 | 21=>some (23,.move .left)
 | 22=>some (24,.move .left)
 | 23=>some (25,.move .left)
 | 24=>some (26,.move .left)
 | 25=>some (27,.write (some false))
 | 26=>some (27,.write (some true))
 | 27=>some (28,.move .right)
 | 28=>some (29,.move .right)
 | 29=>some (20,.move .right)
 | 30=>some (31,.move .left)
 | 31=>some (32,.move .left)
 | 32=>if a.isSome then some (32,.move .left) else some (33,.move .right)
 | _=>none
def B(w:Word):Strip:=w.map some
theorem bytes_append(u v:Word):B (u++v)=B u++B v:=
 map_append
theorem bytes_cons(b:Bool) (u:Word):B (b::u)=some b::B u:=rfl
def right(l r:Strip):Tape (Option Bool):=Tape.mk₂ l r
def left(l r:Strip):Tape (Option Bool):=
 ⟨(ListBlank.mk l).head,(ListBlank.mk l).tail,ListBlank.mk r⟩
theorem turn_left(l r:Strip):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
theorem turn_right(l r:Strip):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
def R(q:State) (l r:Strip):Config:=⟨q,right l r⟩
def L(q:State) (l r:Strip):Config:=⟨q,left l r⟩
abbrev run:=Reg.run M
theorem trim(q:State)(l r:Strip)(n:ℕ):
  R q l (r++List.replicate n none)=R q l r:=by
 have h:ListBlank.mk r=ListBlank.mk (r++List.replicate n none):=
  Quotient.sound (show BlankRel r (r++List.replicate n none) from Or.inl ⟨n,rfl⟩)
 unfold R right Tape.mk₂
 rw[←h]
theorem moveL{q q':State}(l r:Strip)
  (h:M q (right l r).head=some (q',.move .left)):
  run (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Config)=_
 rw[turn_left]
 rfl
theorem moveR{q q':State}(l r:Strip)
  (h:M q (left l r).head=some (q',.move .right)):
  run (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Config)=_
 rw[turn_right]
 rfl
theorem scanL(q:State)(u:Word)(l r:Strip)
  (h:∀b:Bool,M q (some b)=some (q,.move .left)):
  run (L q (B u++l) r) (L q l (B u.reverse++r)) u.length:=by
 induction u generalizing r with
 | nil=>rfl
 | cons b u ih=>
  have hs:run (L q (B (b::u)++l) r) (L q (B u++l) (some b::r)) 1:=by
   change (M q (some b)).map _=_
   rw[h]
   rfl
  simpa only[reverse_cons,bytes_append,append_assoc,length_cons,
   Nat.one_add,show B [b]=[some b] from rfl,singleton_append]
   using chain hs (ih (some b::r))
theorem scanR(q:State)(u:Word)(l r:Strip)
  (h:∀b:Bool,M q (some b)=some (q,.move .right)):
  run (R q l (B u++r)) (R q (B u.reverse++l) r) u.length:=by
 induction u generalizing l with
 | nil=>rfl
 | cons b u ih=>
  have hs:run (R q l (B (b::u)++r)) (R q (some b::l) (B u++r)) 1:=by
   change (M q (some b)).map _=_
   rw[h]
   rfl
  simpa only[reverse_cons,bytes_append,append_assoc,length_cons,
   Nat.one_add,show B [b]=[some b] from rfl,singleton_append]
   using chain hs (ih (some b::l))
def prefixWord(p:Word):=field p.length++p
def stage(p r:Word):Config:=
 R 5 (none::B (prefixWord p).reverse) (B r++none::B p)
theorem begin_run(x:Word):run (R 0 [] (B x)) (stage [] x) 5:=by
 have h0:run (R 0 [] (B x)) (L 1 [] (B x)) 1:=moveL _ _ rfl
 have h1:run (L 1 [] (B x)) (R 5 [none,some false] (B x)) 4:=rfl
 change run _ (R 5 [none,some false] (B x++List.replicate 1 none)) _
 rw[trim]
 exact chain h0 h1
theorem grow_left(u:Word)(b:Bool)(tail:Strip):
  run (R 5 (none::B u.reverse) (some b::tail))
   (R (tag b 14 15) (none::B (true::(u++[b])).reverse) tail)
   (2*u.length+8):=by
 have h0:run (R 5 (none::B u.reverse) (some b::tail))
   (L (tag b 10 11) (B (u++[b]).reverse) (none::tail)) 3:=by
  rw[List.reverse_append,bytes_append]
  cases b <;> rfl
 have h1:=scanL (tag b 10 11) (u++[b]).reverse [] (none::tail)
  (fun _=>by cases b <;> rfl)
 rw[append_nil,reverse_reverse,length_reverse] at h1
 have h2:run (L (tag b 10 11) [] (B (u++[b])++none::tail))
   (R (tag b 12 13) [] (B (true::(u++[b]))++none::tail)) 1:=by
  cases b <;> rfl
 have h3:=scanR (tag b 12 13) (true::(u++[b])) [] (none::tail)
  (fun _=>by cases b <;> rfl)
 rw[append_nil] at h3
 have h4:run (R (tag b 12 13) (B (true::(u++[b])).reverse) (none::tail))
   (R (tag b 14 15) (none::B (true::(u++[b])).reverse) tail) 1:=by
  cases b <;> rfl
 rw[show 2*u.length+8=3+(u++[b]).reverse.length+1+(true::(u++[b])).length+1 by
  simp only[length_reverse,length_append,length_cons,length_nil]; omega,
  length_reverse]
 exact chain (chain (chain (chain h0 h1) h2) h3) h4
theorem grow_right(p r:Word)(b:Bool)(l:Strip):
  run (R (tag b 14 15) l (B r++none::B p))
   (L 19 (B r.reverse++l) (none::B (p++[b])))
   (r.length+2*p.length+4):=by
 have h0:=scanR (tag b 14 15) r l (none::B p) (fun _=>by cases b <;> rfl)
 have h1:run (R (tag b 14 15) (B r.reverse++l) (none::B p))
   (R (tag b 16 17) (none::(B r.reverse++l)) (B p)) 1:=by
  cases b <;> rfl
 have h2:=scanR (tag b 16 17) p (none::(B r.reverse++l)) []
  (fun _=>by cases b <;> rfl)
 rw[append_nil] at h2
 have h3:run (R (tag b 16 17) (B p.reverse++none::(B r.reverse++l)) [])
   (L 18 (B (p++[b]).reverse++none::(B r.reverse++l)) []) 1:=by
  rw[List.reverse_append,bytes_append,append_assoc]
  cases b <;> rfl
 have h4:=scanL 18 (p++[b]).reverse (none::(B r.reverse++l)) [] (fun _=>rfl)
 rw[reverse_reverse,append_nil,length_reverse] at h4
 have h5:run (L 18 (none::(B r.reverse++l)) (B (p++[b])))
   (L 19 (B r.reverse++l) (none::B (p++[b]))) 1:=by
  exact moveL (q:=18) (q':=19) (B r.reverse++l) (none::B (p++[b])) rfl
 rw[show r.length+2*p.length+4=
   r.length+1+p.length+1+(p++[b]).length+1 by
    simp only[length_append,length_cons,length_nil]; omega]
 exact chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5
theorem prefix_snoc(p:Word)(b:Bool):
  prefixWord (p++[b])=true::(prefixWord p++[b]):=by
 simp only[prefixWord,field,length_append,length_cons,length_nil,
  List.replicate_succ,cons_append,append_assoc]
theorem prefix_len(p:Word):(prefixWord p).length=2*p.length+1:=by
 simp only[prefixWord,field,length_append,length_replicate,
  length_cons,length_nil]
 omega
theorem cycle(p r:Word)(b:Bool):
  run (stage p (b::r)) (stage (p++[b]) r)
   (6*p.length+2*r.length+15):=by
 let l:=none::B (prefixWord (p++[b])).reverse
 have h0:=grow_left (prefixWord p) b (B r++none::B p)
 rw[←prefix_snoc] at h0
 have h1:=grow_right p r b l
 have h2:=scanL 19 r.reverse l (none::B (p++[b])) (fun _=>rfl)
 rw[reverse_reverse,length_reverse] at h2
 have h3:run (L 19 l (B r++none::B (p++[b]))) (stage (p++[b]) r) 1:=rfl
 rw[show 6*p.length+2*r.length+15=
   (2*(prefixWord p).length+8)+(r.length+2*p.length+4)+r.length+1 by
    rw[prefix_len]; omega]
 exact chain (chain (chain h0 h1) h2) h3
theorem rounds(p r:Word):
  run (stage p r) (stage (p++r) [])
   (6*p.length*r.length+4*r.length^2+11*r.length):=by
 induction r generalizing p with
 | nil=>rw[append_nil]; rfl
 | cons b r ih=>
  have h:=chain (cycle p r b) (ih (p++[b]))
  rw[append_assoc,singleton_append,length_append,List.length_singleton] at h
  rw[length_cons,show 6*p.length*(r.length+1)+4*(r.length+1)^2+11*(r.length+1)=
   6*p.length+2*r.length+15+(6*(p.length+1)*r.length+4*r.length^2+11*r.length) by ring]
  exact h
theorem slide(p:Word)(l:Strip):
  run (R 20 (none::none::l) (B p))
   (R 20 (none::none::(B p.reverse++l)) []) (7*p.length):=by
 induction p generalizing l with
 | nil=>rfl
 | cons b p ih=>
  have hs:run (R 20 (none::none::l) (B (b::p)))
    (R 20 (none::none::some b::l) (B p)) 7:=by
   cases b <;> rfl
  rw[reverse_cons,bytes_append,append_assoc,
    length_cons,show 7*(p.length+1)=7+7*p.length by omega]
  exact chain hs (ih (some b::l))
theorem rewind(u:Word):
  run (R 20 (none::none::B u.reverse) []) (R 33 [] (B u)) (u.length+4):=by
 have h0:run (R 20 (none::none::B u.reverse) [])
   (L 30 (none::none::B u.reverse) []) 1:=moveL _ _ rfl
 have h1:run (L 30 (none::none::B u.reverse) [])
   (L 32 (B u.reverse) [none,none]) 2:=rfl
 have h2:=scanL 32 u.reverse [] [none,none] (fun _=>rfl)
 rw[append_nil,reverse_reverse,length_reverse] at h2
 have h3:run (L 32 [] (B u++[none,none])) (R 33 [] (B u++[none,none])) 1:=
  moveR _ _ rfl
 rw[←trim 33 [] (B u) 2,show u.length+4=1+2+u.length+1 by omega]
 exact chain (chain (chain h0 h1) h2) h3
theorem finish(p:Word):
  run (stage p []) (R 33 [] (B (prefixWord p++p))) (10*p.length+6):=by
 have h0:run (stage p []) (R 20 (none::none::B (prefixWord p).reverse) (B p)) 1:=rfl
 have h1:=slide p (B (prefixWord p).reverse)
 rw[←bytes_append,←List.reverse_append] at h1
 rw[show 10*p.length+6=1+7*p.length+((prefixWord p++p).length+4) by
    rw[length_append,prefix_len]; omega]
 exact chain (chain h0 h1) (rewind (prefixWord p++p))
theorem exact_run(x:Word):
  run (TM0.init (x.map some)) (R 33 [] (B (field x.length++x++x)))
   (4*x.length^2+21*x.length+11):=by
 have hr:=rounds [] x
 rw[nil_append,length_nil] at hr
 rw[show 4*x.length^2+21*x.length+11=
   5+(6*0*x.length+4*x.length^2+11*x.length)+(10*x.length+6) by ring]
 exact chain (chain (begin_run x) hr) (finish x)
theorem dup{ι:Type}(x:ι→Word):
  BindTM.PC x (fun i=>field (x i).length++x i++x i):=by
 refine ⟨33,M,11,2,fun i=>⟨_,_,?_,exact_run (x i),rfl,rfl⟩⟩
 nlinarith [Nat.zero_le (x i).length]
end Gap.Dup
namespace Gap.Head
open BindTM
theorem mark{ι:Type}(x:ι→Word):
  PC x (fun i=>field (x i).length++x i):=by
 have h:=Reg.copy 0 (fun _=>[]) (fun _=>rfl)
  (fun i=>(x i).length) (fun i=>x i++x i)
 have g:=walk 1 (fun i=>[(x i).length]) (fun _=>rfl) x x (fun _=>[])
 have a:=Dup.dup x
 have e (w:Word):w.flatMap (fun _=>([]:Word))=[]:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,nil_append]
 simp only[flatMap_cons,flatMap_nil,nil_append,append_nil,append_assoc,e] at a h g
 exact seqC a (seqC h g)
end Gap.Head
namespace PairCodec
def pack(x:Word):Word:=x.flatMap (fun b=>[true,b])
theorem pack_length(x:Word):(pack x).length=2*x.length:=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  change (true::b::pack x).length=_
  rw[length_cons,length_cons,length_cons,ih]
  omega
namespace Decode
abbrev State:=Fin 12
abbrev Config:=TM0.Cfg (Option Bool) State
abbrev Cells:=List (Option Bool)
def push(c:Option Bool):State:=
 match c with
 | none=>3
 | some false=>4
 | some true=>5
def carry(b:Bool):State:=if b then 7 else 6
def shift(c a:Option Bool):Option (State×TM0.Stmt (Option Bool)):=
 some (match a with | none=>8 | some b=>carry b,.write c)
def M:Machine 11:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (1,.write none) else some (9,.move .left)
 | 1=>some (2,.move .left)
 | 2=>if a.isSome then some (2,.move .left) else some (3,.move .right)
 | 3=>shift none a
 | 4=>shift (some false) a
 | 5=>shift (some true) a
 | 6=>some (4,.move .right)
 | 7=>some (5,.move .right)
 | 8=>some (11,.move .right)
 | 9=>if a.isSome then some (9,.move .left) else some (10,.move .right)
 | 10=>none
 | _=>some (0,.move .right)
abbrev tick(v:Option Config):=v.bind (TM0.step M)
def run(x y:Config) (k:ℕ):Prop:=tick^[k] (some x)=some y
theorem chain{x y z:Config}{i j:ℕ}(h:run x y i)(g:run y z j):
  run x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,h,g]
def pos(q:State) (l r:Cells):Config:=⟨q,Tape.mk₂ l r⟩
def back(q:State) (l:Word) (r:Cells):Config:=
 ⟨q,⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk r⟩⟩
theorem enter_left(q v:State)(l:Word)(r:Cells)
  (h:M q (ListBlank.mk r).head=some (v,.move .left)):
  run (pos q (l.map some) r) (back v l r) 1:=by
 change (M q (ListBlank.mk r).head).map _=_
 rw[h]
 change some (⟨v,(Tape.mk₂ (l.map some) r).move .left⟩:Config)=_
 simp only[Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail,back]
theorem scan_left(v w:State)(l:Word)(r:Cells)
  (hs:∀b,M v (some b)=some (v,.move .left))
  (he:M v none=some (w,.move .right)):
  run (back v l r) (pos w [] (l.reverse.map some++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>
  change run (back v [] r) (pos w [] r) 1
  change (M v none).map _=_
  rw[he]
  change some (⟨w,(back v [] r).Tape.move .right⟩:Config)=_
  simp only[back,pos,Tape.move,Tape.mk₂,Tape.mk',map_nil,ListBlank.cons_head_tail]
 | cons b l ih=>
  have h:run (back v (b::l) r) (back v l (some b::r)) 1:=by
   change (M v (some b)).map _=_
   rw[hs]
   rfl
  simpa only[reverse_cons,map_append,map_cons,map_nil,append_assoc,
   singleton_append,length_cons,Nat.one_add] using chain h (ih (some b::r))
theorem compress(x:Word)(c:Option Bool)(l r:Cells):
  run (pos (push c) l (x.map some++none::r))
   (pos 11 (x.reverse.map some++c::l) r) (2*x.length+2):=by
 induction x generalizing c l with
 | nil=>
  cases c with
  | none=>rfl
  | some b=>cases b <;> rfl
 | cons b x ih=>
  have step:run (pos (push c) l ((b::x).map some++none::r))
    (pos (push (some b)) (c::l) (x.map some++none::r)) 2:=by
   cases c with
   | none=>cases b <;> rfl
   | some d=>cases d <;> cases b <;> rfl
  rw[length_cons,show 2*(x.length+1)+2=2+(2*x.length+2) by omega]
  simpa only[reverse_cons,map_append,map_cons,map_nil,append_assoc,
   singleton_append] using chain step (ih (some b) (c::l))
theorem trim_blank(l:Cells):ListBlank.mk (l++[none])=ListBlank.mk l:=by
 have h:ListBlank.mk ([none]:Cells)=ListBlank.mk []:=
  ListBlank.cons_head_tail (ListBlank.mk [])
 rw[←ListBlank.append_mk,h,ListBlank.append_mk,append_nil]
def stage(l x:Word):=pos 0 (l.map some) ((pack x).map some)
theorem shrink(l x:Word)(b:Bool):
  run (stage l (b::x)) (stage (b::l) x) (3*l.length+6):=by
 let r:=some b::(pack x).map some
 have erase:run (stage l (b::x)) (pos 1 (l.map some) (none::r)) 1:=rfl
 have start:=enter_left 1 2 l (none::r) rfl
 have scan:=scan_left 2 3 l (none::r) (fun _=>rfl) rfl
 have slide:=compress l.reverse none [] r
 rw[reverse_reverse,length_reverse] at slide
 have he:pos 11 (l.map some++[none]) r=pos 11 (l.map some) r:=by
  unfold pos Tape.mk₂
  rw[trim_blank]
 rw[he] at slide
 have last:run (pos 11 (l.map some) r) (stage (b::l) x) 1:=rfl
 rw[show 3*l.length+6=1+1+(l.length+1)+(2*l.length+2)+1 by omega]
 exact chain (chain (chain (chain erase start) scan) slide) last
theorem process(l x:Word):
  ∃k,2*k=6*l.length*x.length+3*x.length^2+9*x.length∧
   run (stage l x) (stage (x.reverse++l) []) k:=by
 induction x generalizing l with
 | nil=>exact ⟨0,by simp,rfl⟩
 | cons b x ih=>
  obtain ⟨k,hk,h⟩:=ih (b::l)
  refine ⟨3*l.length+6+k,?_,?_⟩
  ·rw[length_cons] at hk ⊢
   rw[Nat.mul_add 2 _ k,hk]
   ring
  ·simpa only[reverse_cons,append_assoc,singleton_append] using
    chain (shrink l x b) h
theorem exact_run(x:Word):
  ∃k,2*k=3*x.length^2+11*x.length+4∧
   run (TM0.init ((pack x).map some)) (pos 10 [] (x.map some)) k:=by
 obtain ⟨k,hk,h⟩:=process [] x
 simp only[append_nil,length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at hk h
 have h0:=enter_left 0 9 x.reverse [] rfl
 have h1:=scan_left 9 10 x.reverse [] (fun _=>rfl) rfl
 rw[reverse_reverse,length_reverse,append_nil] at h1
 refine ⟨k+1+(x.length+1),?_,chain (chain h h0) h1⟩
 omega
theorem clean(x:Word):BindTM.Clean M (pack x) x (2*((pack x).length+1)^2):=by
 obtain ⟨k,hk,hr⟩:=exact_run x
 refine ⟨k,_,?_,hr,rfl,rfl⟩
 rw[pack_length,show 2*(2*x.length+1)^2=8*x.length^2+8*x.length+2 by ring]
 omega
end Decode
theorem decode:BindTM.PC (fun x:Word=>x.flatMap (fun b=>[true,b])) id:=
 ⟨11,Decode.M,2,2,Decode.clean⟩
theorem encode_family{ι:Type}(x:ι→Word):
  BindTM.PC x (fun i=>pack (x i)):=by
 have h:=Gap.walk 0 (fun _=>[]) (fun _=>rfl) x (fun _=>[]) (fun b=>[true,b])
 simp only[flatMap_nil,nil_append,append_nil] at h
 exact BindTM.seqC (Gap.Head.mark x) h
theorem decode_family{ι:Type}(x:ι→Word):
  BindTM.PC (fun i=>pack (x i)) x:=
 ⟨11,Decode.M,2,2,fun i=>Decode.clean (x i)⟩
end PairCodec
namespace PairSim
abbrev A:=Option Bool
abbrev B:=ListBlank A
abbrev Q(s:ℕ):=Fin 17×Fin (s+1)
abbrev PairCfg(s:ℕ):=TM0.Cfg A (Q s)
variable {s:ℕ}
def tag(a:A):=a.map (fun _=>true)
def encode(x:Word):Word:=x.flatMap (fun b=>[true,b])
def renc(r:B):B:=r.flatMap (fun a=>[tag a,a]) ⟨2,rfl⟩
def lenc(l:List A):B:=ListBlank.mk (l.flatMap (fun a=>[a,some true]))
theorem rcons(r:B)(a:A):
  renc (r.cons a)=((renc r).cons a).cons (tag a):=by
 rw[renc,ListBlank.cons_flatMap]
 rfl
theorem rsplit(r:B):
  renc r=((renc r.tail).cons r.head).cons (tag r.head):=by
 rw[←rcons,ListBlank.cons_head_tail]
theorem rword(x:Word):renc (ListBlank.mk (x.map some))=
  ListBlank.mk ((encode x).map some):=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  change renc ((ListBlank.mk (x.map some)).cons (some b))=_
  rw[rcons,ih]
  rfl
def machine(M:Machine s):TM0.Machine A (Q s):=fun ⟨p,q⟩ a=>
 match p.val with
 | 0=>some ((1,q),.move .right)
 | 1=>
  match M q a with
  | none=>some ((8,q),.move .left)
  | some (j,.write b)=>some ((1,j),.write b)
  | some (j,.move .left)=>some ((if a.isSome then 2 else 3,j),.move .left)
  | some (j,.move .right)=>some ((4,j),.move .left)
 | 2=>some ((6,q),.write (some true))
 | 3=>some ((6,q),.write none)
 | 4=>some ((5,q),.write (some true))
 | 5=>some ((7,q),.move .right)
 | 6=>some ((1,q),.move .left)
 | 7=>some ((0,q),.move .right)
 | 8=>some ((9,q),.write (some true))
 | 9=>some ((10,q),.move .left)
 | 10=>some ((11,q),.write none)
 | 11=>some ((12,q),.move .left)
 | 12=>if a.isSome then some ((9,q),.write none) else some ((13,q),.move .right)
 | 13=>if a.isSome then some ((14,q),.move .right) else some ((13,q),.move .right)
 | 14=>some ((if a.isSome then 15 else 16,q),.move .left)
 | 16=>some ((15,q),.write none)
 | _=>none
def cfg(q:Fin (s+1)) (a:A) (l:List A) (u:A) (r:B):PairCfg s:=
 ⟨(1,q),a,(lenc l).cons u,renc r⟩
def run(M:Machine s) (x y:PairCfg s) (k:ℕ):Prop:=
 (fun o=>Option.bind o (TM0.step (machine M)))^[k] (some x)=some y
variable (M:Machine s)(q j:Fin (s+1))(a:A)(l:List A)(u:A)(r:B)
theorem chain{x y z:PairCfg s}{k t:ℕ}(h:run M x y k)(g:run M y z t):
  run M x z (k+t):=by
 unfold run at*
 rw[Nat.add_comm k t,Function.iterate_add_apply,h,g]
theorem write(b:A)(h:M q a=some (j,.write b)):
  run M (cfg q a l u r) (cfg j b l u r) 1:=by
 change (machine M (1,q) a).map _=_
 simp only[machine,h]
 rfl
theorem right(h:M q a=some (j,.move .right)):
  run M (cfg q a l u r) (cfg j r.head (a::l) (tag r.head) r.tail) 5:=by
 unfold run cfg
 rw[rsplit r]
 revert r
 intro r
 refine r.induction_on ?_
 intro r
 simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
  TM0.step,machine,h,Tape.move,Tape.write]
 rfl
theorem left(h:M q a=some (j,.move .left)):
  ∃b v,ListBlank.mk l=(ListBlank.mk l.tail).cons b∧
  run M (cfg q a l u r) (cfg j b l.tail v (r.cons a)) 3:=by
 cases l with
 | nil=>
  refine ⟨none,none,?_,?_⟩
  ·exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List A))).symm
  have e:(lenc []).cons none=lenc []:=ListBlank.cons_head_tail (ListBlank.mk ([]:List A))
  unfold run cfg
  rw[rcons,List.tail_nil,e]
  cases a <;> simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,
   Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
 | cons b l=>
  refine ⟨b,some true,rfl,?_⟩
  unfold run cfg
  rw[rcons]
  cases a <;> simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,
   Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
theorem simulate(x:Word)(k:ℕ)(z:BindTM.Cfg s)
  (e:(BindTM.tick M)^[k] (some (TM0.init (x.map some)))=some z):
  ∃(d:ℕ) (w:List A) (v:A),d≤5*k+1∧w.length≤k∧
  ListBlank.mk w=z.Tape.left∧
  run M (TM0.init ((encode x).map some)) (cfg z.q z.Tape.head w v z.Tape.right) d:=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at e
  subst z
  refine ⟨1,[],tag (ListBlank.mk (x.map some)).head,by decide,by decide,rfl,?_⟩
  unfold TM0.init Tape.mk₁ Tape.mk₂
  rw[←rword,rsplit]
  cases x <;> rfl
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at e
  cases ht:(BindTM.tick M)^[k] (some (TM0.init (x.map some))) with
  | none=>rw[ht] at e; change (none:Option (BindTM.Cfg s))=some z at e; cases e
  | some y=>
   obtain ⟨d,w,v,hd,hw,hl,hr⟩:=ih y ht
   rw[ht] at e
   change TM0.step M y=some z at e
   simp only[TM0.step,Option.map_eq_some_iff] at e
   rcases e with ⟨⟨j,u⟩,h,rfl⟩
   cases u with
   | write b=>exact ⟨d+1,w,v,by omega,by omega,hl,chain M hr (write M _ _ _ _ _ _ b h)⟩
   | move dir=>
    cases dir with
    | right=>
     refine ⟨d+5,y.Tape.head::w,tag y.Tape.right.head,by omega,by simp; omega,?_,
      chain M hr (right M _ _ _ _ _ _ h)⟩
     change (ListBlank.mk w).cons _=y.Tape.left.cons _
     rw[hl]
    | left=>
     obtain ⟨b,t,he,hs⟩:=left M y.q j y.Tape.head w v y.Tape.right h
     have hb:y.Tape.left.head=b:=by rw[←hl,he,ListBlank.head_cons]
     refine ⟨d+3,w.tail,t,by omega,by simp; omega,?_,?_⟩
     ·change ListBlank.mk w.tail=y.Tape.left.tail
      rw[←hl,he,ListBlank.tail_cons]
     ·change run M _ (cfg j y.Tape.left.head w.tail t (y.Tape.right.cons y.Tape.head)) _
      rw[hb]
      exact chain M hr hs
def pad:ℕ→B→B
 | 0,b=>b
 | n+1,b=>(pad n b).cons none
theorem pad_step(n:ℕ) (b:B):pad n (b.cons none)=pad (n+1) b:=by
 induction n with
 | zero=>rfl
 | succ n ih=>exact congrArg (ListBlank.cons none) ih
def atHead(p:Fin 17) (q:Fin (s+1)) (l:B) (r:B):PairCfg s:=⟨(p,q),Tape.mk' l r⟩
def emp:B:=ListBlank.mk []
theorem clear(b:B):
  run M (atHead 9 q (lenc l) b) (atHead 13 q emp (pad (2*l.length+1) b)) (4*l.length+4):=by
 induction l generalizing b with
 | nil=>
  have h:emp.cons none=emp:=ListBlank.cons_head_tail emp
  obtain ⟨v,d,rfl⟩:=ListBlank.exists_cons b
  refine d.induction_on ?_
  intro w
  change run M _ (atHead 13 q emp ((ListBlank.mk (v::w)).cons none)) 4
  rw[show atHead 13 q emp ((ListBlank.mk (v::w)).cons none)=
    atHead 13 q (emp.cons none) ((ListBlank.mk (v::w)).cons none) by rw[h]]
  unfold run
  rfl
 | cons a l ih=>
  have h:run M (atHead 9 q (lenc (a::l)) b)
    (atHead 9 q (lenc l) ((b.cons none).cons none)) 4:=by
   obtain ⟨v,d,rfl⟩:=ListBlank.exists_cons b
   refine d.induction_on ?_
   intro w
   unfold run
   rfl
  have H:=chain M h (ih ((b.cons none).cons none))
  rw[pad_step,pad_step] at H
  rw[length_cons,show 2*(l.length+1)+1=2*l.length+1+1+1 by omega,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact H
theorem sweep(b:B)(n:ℕ):
  run M (atHead 13 q emp (pad n b)) (atHead 13 q emp b) n:=by
 induction n with
 | zero=>unfold run; rfl
 | succ n ih=>
  have one:run M (atHead 13 q emp (pad (n+1) b)) (atHead 13 q emp (pad n b)) 1:=by
   rw[pad]
   generalize pad n b=c
   have e:emp.cons none=emp:=ListBlank.cons_head_tail emp
   refine c.induction_on ?_
   intro w
   rw[show atHead 13 q emp (ListBlank.mk w)=
    atHead 13 q (emp.cons none) (ListBlank.mk w) by rw[e]]
   unfold run
   rfl
  rw[show n+1=1+n by omega] at*
  exact chain M one ih
theorem finish(h:M q a=none):
  ∃k,k≤6*l.length+11∧
   run M (cfg q a l u r) (atHead 15 q emp (renc (r.cons a))) k:=by
 let b:=((renc r).cons a).cons (some true)
 have ini:run M (cfg q a l u r) (atHead 9 q (lenc l) b) 2:=by
  unfold run cfg b
  generalize renc r=c
  refine c.induction_on ?_
  intro w
  simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
   TM0.step,machine,h,Tape.move,Tape.write]
  rfl
 have t:=chain M (chain M ini (clear M q l b)) (sweep M q b (2*l.length+1))
 have last:∃k,k≤3∧run M (atHead 13 q emp b) (atHead 15 q emp (renc (r.cons a))) k:=by
  unfold b run
  rw[rcons]
  generalize renc r=w
  refine w.induction_on ?_
  intro w
  cases a with
  | none=>exact ⟨3,by decide,rfl⟩
  | some a=>exact ⟨2,by decide,rfl⟩
 obtain ⟨d,hd,hf⟩:=last
 exact ⟨_,by omega,chain M t hf⟩
def labels(s:ℕ):Q s ≃ Fin (17*s+16+1):=
 finProdFinEquiv.trans (finCongr (by omega))
theorem labels_zero:labels s default=0:=by
 apply Fin.ext
 change (0+(s+1)*0:ℕ)=0
 simp
def linear:Machine (17*s+16):=fun i b=>
 (machine M ((labels s).symm i) b).map fun ju=>(labels s ju.1,ju.2)
def relabel(x:PairCfg s):BindTM.Cfg (17*s+16):=⟨labels s x.q,x.Tape⟩
theorem one_tick(z:PairCfg s):
  BindTM.tick (linear M) (some (relabel z))=(TM0.step (machine M) z).map relabel:=by
 rcases z with ⟨p,T⟩
 simp only[BindTM.tick,Option.bind_some,relabel,TM0.step,linear,Equiv.symm_apply_apply]
 cases h:machine M p T.head with
 | none=>rfl
 | some ju=>rcases ju with ⟨j,u⟩; cases u <;> rfl
theorem run_linear(x y:PairCfg s)(k:ℕ)(h:run M x y k):
  (BindTM.tick (linear M))^[k] (some (relabel x))=some (relabel y):=by
 let f:=fun o=>Option.bind o (TM0.step (machine M))
 have H:∀i,(BindTM.tick (linear M))^[i] (some (relabel x))=
   (f^[i] (some x)).map relabel:=by
  intro i
  induction i with
  | zero=>rfl
  | succ i ih=>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply' f,ih]
   cases e:f^[i] (some x) with
   | none=>rfl
   | some z=>exact one_tick M z
 rw[H]
 change f^[k] (some x)=some y at h
 rw[h]
 rfl
theorem cleans(x y:Word)(t:ℕ)(h:OutputsWithin M x y t):
  BindTM.Clean (linear M) (encode x) (encode y) (11*t+12):=by
 obtain ⟨z,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hy⟩:=h
 change k≤t at hk
 obtain ⟨d,w,v,hd,hw,_,hr⟩:=simulate M x k z he
 have halt:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 obtain ⟨j,hj,hf⟩:=finish M _ _ w v z.Tape.right halt
 change z.Tape.right.cons z.Tape.head=ListBlank.mk (y.map some) at hy
 rw[hy,rword] at hf
 have rr:=run_linear M _ _ _ (chain M hr hf)
 have init:relabel (TM0.init ((encode x).map some):PairCfg s)=
   TM0.init ((encode x).map some):=by
  unfold relabel TM0.init
  rw[labels_zero]
  rfl
 rw[init] at rr
 refine ⟨d+j,_,by omega,rr,?_,rfl⟩
 change BindTM.tick (linear M) (some (relabel _))=none
 rw[one_tick]
 rfl
theorem encoded_clean{ι:Type}{x y:ι→Word}(h:PolyTransduces x y):
  BindTM.PC (fun i=>encode (x i)) (fun i=>encode (y i)):=by
 obtain ⟨s,N,a,p,ht⟩:=h
 refine ⟨_,linear N,11*a+12,p,fun i=>?_⟩
 obtain ⟨k,z,hk,he,hh,hy⟩:=cleans N _ _ _ (ht i)
 refine ⟨k,z,?_,he,hh,hy⟩
 have hp:(x i).length+1≤(encode (x i)).length+1:=by
  change (x i).length+1≤(PairCodec.pack (x i)).length+1
  rw[PairCodec.pack_length]
  omega
 have ha:=Nat.pow_le_pow_left hp p
 have hb:1≤((encode (x i)).length+1)^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 rw[Nat.add_mul,Nat.mul_assoc]
 exact le_trans hk (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
  (by simpa only[Nat.mul_one] using (Nat.mul_le_mul_left 12 hb)))
theorem clean{ι:Type}{x y:ι→Word}(h:PolyTransduces x y):
  BindTM.PC x y:=
 BindTM.seqC (BindTM.seqC (PairCodec.encode_family x) (encoded_clean h))
  (PairCodec.decode_family y)
end PairSim
namespace Gap
open BindTM
abbrev Store:=Tape (Option Bool)
def Framed(a b:Store) (n:ℕ) (w:Word):Prop:=
 (∀i:ℤ,i<n→b.nth i=a.nth i)∧
 (∀j:ℕ,b.nth ((n+j:ℕ):ℤ)=(w.map some).getI j)
theorem Framed.head{a b n w}(h:Framed a b n w)(hn:1≤n):
  b.head=a.head:=h.1 0 (by omega)
theorem Framed.unique{a b c n w}(h:Framed a b n w)(g:Framed a c n w):
  b=c:=by
 have he (i:ℤ):b.nth i=c.nth i:=by
  by_cases hi:i<n
  ·rw[h.1 i hi,g.1 i hi]
  ·have e:i=((n+(i.toNat-n):ℕ):ℤ):=by omega
   rw[e,h.2,g.2]
 rw[←Tape.mk'_left_right₀ b,←Tape.mk'_left_right₀ c]
 congr 1
 ·exact ListBlank.ext fun j=>he (Int.negSucc j)
 ·apply ListBlank.ext
  intro j
  rw[Tape.right₀_nth,Tape.right₀_nth,he]
theorem gap_framed(u:Word)(m:ℕ)(w:Word):
  Framed (Tape.mk₁ (u.map some)) (Tape.mk₁ (gap u m w)) (u.length+m) w:=by
 let l:=u.map some++List.replicate m none
 have hl:l.length=u.length+m:=by simp[l]
 have nth (x:List (Option Bool)) (i:ℕ):(Tape.mk₁ x).nth i=x.getI i:=by
  rw[Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,ListBlank.nth_mk]
 constructor
 ·intro i hi
  cases i with
  | negSucc n=>rfl
  | ofNat n=>
   change (n:ℤ)<((u.length+m:ℕ):ℤ) at hi
   change (Tape.mk₁ (l++w.map some)).nth (n:ℤ)=(Tape.mk₁ (u.map some)).nth (n:ℤ)
   rw[nth,nth,List.getI_append _ _ _ (by omega)]
   by_cases h:n<(u.map some).length
   ·exact List.getI_append _ _ _ h
   ·have h':(u.map some).length≤n:=by omega
    have he:n-(u.map some).length<(List.replicate m (none:Option Bool)).length:=by
     simp only[List.length_map,length_replicate] at*
     omega
    unfold l
    rw[List.getI_append_right _ _ _ h',List.getI_eq_default _ h',
     List.getI_eq_getElem _ he,List.getElem_replicate]
    rfl
 ·intro j
  change (Tape.mk₁ (l++w.map some)).nth ((u.length+m+j:ℕ):ℤ)=_
  rw[nth,List.getI_append_right _ _ _ (by omega),hl,Nat.add_sub_cancel_left]
theorem Framed.left{a b n w}(h:Framed a b n w):
  Framed (a.move .left) (b.move .left) (n+1) w:=by
 constructor
 ·intro i hi
  rw[Tape.move_left_nth,Tape.move_left_nth,h.1 _ (by omega)]
 ·intro j
  rw[Tape.move_left_nth,show ((n+1+j:ℕ):ℤ)-1=((n+j:ℕ):ℤ) by omega,h.2]
theorem Framed.right{a b n w}(h:Framed a b n w)(hn:1≤n):
  Framed (a.move .right) (b.move .right) (n-1) w:=by
 constructor
 ·intro i hi
  rw[Tape.move_right_nth,Tape.move_right_nth,h.1 _ (by omega)]
 ·intro j
  rw[Tape.move_right_nth,show ((n-1+j:ℕ):ℤ)+1=((n+j:ℕ):ℤ) by omega,h.2]
theorem Framed.write{a b n w}(h:Framed a b n w)(hn:1≤n)(x:Option Bool):
  Framed (a.write x) (b.write x) n w:=by
 constructor
 ·intro i hi
  rw[Tape.write_nth,Tape.write_nth,h.1 _ hi]
 ·intro j
  rw[Tape.write_nth,ite_eq_right (by omega),h.2]
variable {s:ℕ}
theorem frame_step(M:Machine s)(z z':Cfg s)(b:Store)(n:ℕ)(w:Word)
  (h:Framed z.Tape b n w) (hn:1≤n) (he:TM0.step M z=some z'):
  ∃n' b',n≤n'+1∧n'≤n+1∧Framed z'.Tape b' n' w∧
   TM0.step M ⟨z.q,b⟩=some ⟨z'.q,b'⟩:=by
 simp only[TM0.step,Option.map_eq_some_iff] at he
 rcases he with ⟨⟨q,act⟩,hq,rfl⟩
 cases act with
 | write x=>
  refine ⟨n,b.write x,by omega,by omega,h.write hn x,?_⟩
  simp only[TM0.step,h.head hn,hq]
  rfl
 | move d=>
  cases d with
  | left=>
   refine ⟨n+1,b.move .left,by omega,le_rfl,h.left,?_⟩
   simp only[TM0.step,h.head hn,hq]
   rfl
  | right=>
   refine ⟨n-1,b.move .right,by omega,by omega,h.right hn,?_⟩
   simp only[TM0.step,h.head hn,hq]
   rfl
theorem frame_steps(M:Machine s)(u w:Word)(m k:ℕ)(z:Cfg s)
  (he:(tick M)^[k] (some (TM0.init (u.map some)))=some z) (hm:k≤u.length+m):
  ∃n b,u.length+m≤n+k∧n≤u.length+m+k∧Framed z.Tape b n w∧
   (tick M)^[k] (some (TM0.init (gap u m w)))=some ⟨z.q,b⟩:=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he
  subst z
  exact ⟨u.length+m,_,by omega,by omega,gap_framed u m w,rfl⟩
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hz:(tick M)^[k] (some (TM0.init (u.map some))) with
  | none=>
   rw[hz] at he
   change (none:Option (Cfg s))=some z at he
   cases he
  | some y=>
   rw[hz] at he
   obtain ⟨n,b,lo,hi,hb,hr⟩:=ih y hz (by omega)
   obtain ⟨n',b',lo',hi',hb',hs⟩:=frame_step M y z b n w hb (by omega) he
   refine ⟨n',b',by omega,by omega,hb',?_⟩
   rw[hr]
   exact hs
theorem splice{s:ℕ}(M:Machine s)(u v w:Word)(t m:ℕ)
  (h:BindTM.Clean M u v t) (hm:2*t+1≤m):
  ∃d,1≤d∧d≤u.length+m+t∧Run M (gap u m w) (gap v d w) t:=by
 have hv:=CB.output_bound M u v t (forget h)
 obtain ⟨k,z,hk,he,hh,ht⟩:=h
 obtain ⟨n,b,lo,hi,hb,hr⟩:=frame_steps M u w m k z he (by omega)
 let d:=n-v.length
 have hd:1≤d:=by unfold d; omega
 refine ⟨d,hd,by unfold d; omega,k,⟨z.q,b⟩,hk,hr,?_,?_⟩
 ·have eq:b.head=z.Tape.head:=hb.head (by omega)
  have stop:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  simp only[TM0.step,eq,stop,Option.map_none]
 ·have hf:=gap_framed v d w
  rw[show v.length+d=n by unfold d; omega,←ht] at hf
  exact hb.unique hf
end Gap
namespace Gap.Close
open BindTM
open Reg (run chain)
abbrev Cells:=List (Option Bool)
def R(q:Fin 17) (l:Word) (r:Cells):Cfg 16:=
 ⟨q,Tape.mk₂ (l.map some) r⟩
def pull(last:Bool):Fin 17:=if last then 3 else 2
def finish(last:Bool):Fin 17:=if last then 16 else 0
def machine:Machine 16:=fun q a=>
 match q.val with
 | 0=>some (if a.isSome then 0 else 1,.move .right)
 | 1=>some (pull a.isSome,.move .left)
 | 2=>some (4,.move .left)
 | 3=>some (5,.move .left)
 | 4=>some (match a with | none=>12 | some b=>if b then 7 else 6,.move .right)
 | 5=>some (match a with | none=>13 | some b=>if b then 9 else 8,.move .right)
 | 6=>some (10,.write (some false))
 | 7=>some (10,.write (some true))
 | 8=>some (11,.write (some false))
 | 9=>some (11,.write (some true))
 | 10=>some (2,.move .left)
 | 11=>some (3,.move .left)
 | 12=>some (14,.write none)
 | 13=>some (15,.write none)
 | 14=>some (0,.move .right)
 | 15=>some (16,.move .right)
 | _=>none
theorem scan(v l:Word)(r:Cells):
  run machine (R 0 l (v.map some++r)) (R 0 (v.reverse++l) r) v.length:=by
 induction v generalizing l with
 | nil=>rfl
 | cons a v ih=>
  have h:run machine (R 0 l (some a::(v.map some++r)))
    (R 0 (a::l) (v.map some++r)) 1:=rfl
  simpa only[map_cons,cons_append,length_cons,reverse_cons,
   append_assoc,nil_append,Nat.one_add,Nat.succ_eq_add_one] using chain h (ih (a::l))
theorem shift(last:Bool)(l:Word)(b:Option Bool)(r:Cells):
  run machine (R (pull last) l (b::r))
   (R (finish last) [] (l.reverse.map some++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:Cells):=
   ListBlank.cons_head_tail (ListBlank.mk [])
  have h:run machine (R (pull last) [] (b::r))
    (R (if last then 13 else 12) [] (b::r)) 2:=by
   cases last
   ·change some (⟨12,((Tape.mk₂ [] (b::r)).move .left).move .right⟩:Cfg 16)=_
    rw[Tape.move_left_right]
    rfl
   ·change some (⟨13,((Tape.mk₂ [] (b::r)).move .left).move .right⟩:Cfg 16)=_
    rw[Tape.move_left_right]
    rfl
  have h':run machine (R (if last then 13 else 12) [] (b::r))
    (R (finish last) [] r) 2:=by
   cases last
   ·change some (⟨0,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk r)⟩:Cfg 16)=_
    rw[he]
    rfl
   ·change some (⟨16,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk r)⟩:Cfg 16)=_
    rw[he]
    rfl
  exact chain (i:=2) (j:=2) h h'
 | cons a l ih=>
  have h:run machine (R (pull last) (a::l) (b::r))
    (R (pull last) l (some a::some a::r)) 4:=by
   cases last <;> cases a <;> rfl
  rw[reverse_cons,map_append,append_assoc,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih (some a) (some a::r))
theorem once(v:Word)(b:Option Bool)(r:Cells):
  run machine (R 0 [] (v.map some++none::b::r))
   (R (finish b.isSome) [] (v.map some++b::r)) (5*v.length+6):=by
 have h:=scan v [] (none::b::r)
 rw[append_nil] at h
 have look:run machine (R 0 v.reverse (none::b::r))
   (R (pull b.isSome) v.reverse (none::b::r)) 2:=by
  cases b <;> rfl
 have g:=shift b.isSome v.reverse none (b::r)
 rw[reverse_reverse,length_reverse] at g
 rw[show 5*v.length+6=v.length+2+(4*v.length+4) by omega]
 exact chain (chain h look) g
theorem exact_run(v:Word)(a:Bool)(w:Word)(d:ℕ):
  run machine (R 0 [] (gap v (d+1) (a::w)))
   (R 16 [] ((v++a::w).map some)) ((d+1)*(5*v.length+6)):=by
 induction d with
 | zero=>
  rw[map_append,Nat.zero_add,one_mul,gap,append_assoc]
  exact once v (some a) (w.map some)
 | succ d ih=>
  have h:=once v none (List.replicate d none++(a::w).map some)
  simp only[gap,append_assoc,List.replicate_succ,cons_append] at ih ⊢
  rw[Nat.succ_mul,Nat.add_comm]
  exact chain h ih
theorem tight(v w:Word)(d:ℕ)(hw:w≠[])(hd:1≤d):
  Run machine (gap v d w) ((v++w).map some) (d*(5*v.length+6)):=by
 cases w with
 | nil=>contradiction
 | cons a w=>
  cases d with
  | zero=>omega
  | succ d=>exact ⟨_,_,le_rfl,exact_run v a w d,rfl,rfl⟩
end Gap.Close
namespace Gap.Skip
open BindTM
private def pairs(x:Word):=x.flatMap (fun b=>[true,b])
def pack(x:Word):=x.flatMap (fun b=>[true,b])++[false]
private theorem pairs_length(x:Word):(pairs x).length=2*x.length:=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  rw[show pairs (b::x)=true::b::pairs x from rfl]
  simp only[length_cons,ih]
  omega
theorem length(x:Word):(pack x).length=2*x.length+1:=by
 change (pairs x++[false]).length=_
 rw[length_append,pairs_length]
 rfl
private abbrev Raw:=List (Option Bool)
private abbrev ones(n:ℕ):Raw:=List.replicate n (some true)
private abbrev blanks(n:ℕ):Raw:=List.replicate n none
variable {s:ℕ}
private def R(q:Fin (s+1)) (l r:Raw):Cfg s:=⟨q,Tape.mk₂ l r⟩
private def L(q:Fin (s+1)) (l r:Raw):Cfg s:=
 ⟨q,(Tape.mk₂ l r).move .left⟩
private def Steps(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
private theorem chain{M:Machine s}{x y z:Cfg s}{a b:ℕ}
  (f:Steps M x y a) (g:Steps M y z b):Steps M x z (a+b):=by
 unfold Steps at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
private theorem left_cons(q:Fin (s+1))(a:Option Bool)(l r:Raw):
  L q (a::l) r=R q l (a::r):=by
 have h:(Tape.mk₂ l (a::r)).move .right=Tape.mk₂ (a::l) r:=rfl
 unfold L R
 rw[←h,Tape.move_right_left]
private theorem go_left(M:Machine s)(q j:Fin (s+1))(a:Option Bool)
  (l r:Raw) (h:M q a=some (j,.move .left)):
  Steps M (L q (a::l) r) (L j l (a::r)) 1:=by
 rw[left_cons]
 change (M q a).map _=_
 rw[h]
 rfl
private theorem rewind(M:Machine s)(q e:Fin (s+1))
  (hm:∀b:Bool,M q (some b)=some (q,.move .left))
  (ht:M q none=some (e,.move .right)) (l:Word) (r:Raw):
  Steps M (L q (l.map some) r) (R e [] (l.reverse.map some++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>
  change (M q none).map _=_
  rw[ht]
  change some (⟨e,((Tape.mk₂ [] r).move .left).move .right⟩:Cfg s)=_
  rw[Tape.move_left_right]
  rfl
 | cons b l ih=>
  simpa only[reverse_cons,map_append,map_cons,map_nil,
   append_assoc,singleton_append,length_cons,Nat.one_add] using
   chain (go_left M q q (some b) (l.map some) r (hm b)) (ih (some b::r))
def machine:Machine 6:=fun q a=>
 match q.val with
 | 0=>if a=some true then some (6,.move .right) else some (1,.move .right)
 | 1=>if a=some true then some (2,.write none) else some (3,.write none)
 | 2=>some (1,.move .right)
 | 3=>if a.isSome then some (4,.move .left) else some (3,.move .left)
 | 4=>if a.isSome then some (4,.move .left) else some (5,.move .right)
 | 6=>some (0,.move .right)
 | _=>none
private theorem scanPairs(x:Word)(l r:Raw):
  Steps machine (R 0 l ((pairs x).map some++r))
   (R 0 ((pairs x).reverse.map some++l) r) (2*x.length):=by
 induction x generalizing l with
 | nil=>rfl
 | cons b x ih=>
  have step:Steps machine (R 0 l ((pairs (b::x)).map some++r))
    (R 0 (some b::some true::l) ((pairs x).map some++r)) 2:=rfl
  rw[length_cons,show 2*(x.length+1)=2+2*x.length by omega]
  simpa only[show pairs (b::x)=true::b::pairs x from rfl,
   reverse_cons,map_append,map_cons,map_nil,
   append_assoc,cons_append,nil_append] using
   chain step (ih (some b::some true::l))
private theorem erase(m:ℕ)(l r:Raw):
  Steps machine (R 1 l (ones m++some false::r))
   (R 3 (blanks m++l) (none::r)) (2*m+1):=by
 induction m generalizing l with
 | zero=>rfl
 | succ m ih=>
  have step:Steps machine (R 1 l (ones (m+1)++some false::r))
    (R 1 (none::l) (ones m++some false::r)) 2:=by
   rw[show ones (m+1)=some true::ones m from List.replicate_succ]
   rfl
  rw[show blanks (m+1)=blanks m++[none] from List.replicate_succ',
   append_assoc,singleton_append,show 2*(m+1)+1=2+(2*m+1) by omega]
  exact chain step (ih (none::l))
private theorem cross(m:ℕ)(l r:Raw):
  Steps machine (L 3 (blanks m++l) r) (L 3 l (blanks m++r)) m:=by
 induction m generalizing r with
 | zero=>rfl
 | succ m ih=>
  have step:Steps machine (L 3 (blanks (m+1)++l) r)
    (L 3 (blanks m++l) (none::r)) 1:=by
   rw[show blanks (m+1)=none::blanks m from List.replicate_succ]
   exact go_left machine 3 3 none _ _ rfl
  have e:blanks (m+1)++r=blanks m++none::r:=by
   rw[show blanks (m+1)=blanks m++[none] from List.replicate_succ',
    append_assoc,singleton_append]
  rw[e,Nat.add_comm m 1]
  simpa only[Nat.add_comm] using chain step (ih (none::r))
theorem prep(x:Word)(m:ℕ)(w:Word):
  Run machine ((pack x++field m++w).map some) (gap (pack x) (m+1) w)
   (20*(x.length+m+1)):=by
 let r:=w.map some
 let u:=some false::(pairs x).reverse.map some
 let v:=ones m++some false::r
 have a:=scanPairs x [] (some false::v)
 rw[append_nil] at a
 have b:Steps machine (R 0 ((pairs x).reverse.map some) (some false::v))
   (R 1 u v) 1:=rfl
 have c:=erase m u r
 have d:Steps machine (R 3 (blanks m++u) (none::r))
   (L 3 (blanks m++u) (none::r)) 1:=rfl
 have e:=cross m u (none::r)
 have f:=go_left machine 3 4 (some false) ((pairs x).reverse.map some)
  (blanks m++none::r) rfl
 have g:=rewind machine 4 5 (fun _=>rfl) rfl (pairs x).reverse
  (some false::(blanks m++none::r))
 rw[length_reverse,pairs_length,reverse_reverse] at g
 have h:=chain (chain (chain (chain (chain (chain a b) c) d) e) f) g
 have input:((pack x++field m++w).map some)=
   (pairs x).map some++some false::v:=by
  simp[pack,pairs,field,ones,v,r,List.map_replicate,append_assoc]
 have output:gap (pack x) (m+1) w=
   (pairs x).map some++some false::(blanks m++none::r):=by
  simp only[gap,pack,pairs,map_append,map_cons,map_nil,
   append_assoc,cons_append,nil_append,blanks,r,List.replicate_succ']
 rw[input,output]
 refine ⟨_,_,?_,h,rfl,rfl⟩
 omega
private theorem scan(M:Machine s)(q:Fin (s+1))(xs l r:Raw)
  (h:∀a∈xs,M q a=some (q,.move .right)):
  Steps M (R q l (xs++r)) (R q (xs.reverse++l) r) xs.length:=by
 induction xs generalizing l with
 | nil=>rfl
 | cons a xs ih=>
  have step:Steps M (R q l (a::(xs++r))) (R q (a::l) (xs++r)) 1:=by
   change (M q a).map _=_
   rw[h a List.mem_cons_self]
   rfl
  simpa only[cons_append,reverse_cons,append_assoc,
   nil_append,length_cons,Nat.one_add] using
   chain step (ih (a::l) (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
def stripMachine:Machine 4:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (0,.move .right) else some (1,.move .left)
 | 1=>some (2,.write none)
 | 2=>some (3,.move .left)
 | 3=>if a.isSome then some (3,.move .left) else some (4,.move .right)
 | _=>none
theorem strip(x:Word):
  BindTM.Clean stripMachine (x++[false]) x (20*(x.length+1)):=by
 have a:=scan stripMachine 0 (x.map some) [] [some false] (by
  intro b hb
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
  rfl)
 simp only[append_nil,List.length_map,←List.map_reverse] at a
 let l:=x.reverse.map some
 have b:Steps stripMachine (R 0 l [some false]) (R 0 (some false::l) []) 1:=rfl
 have c:Steps stripMachine (R 0 (some false::l) []) (L 1 (some false::l) []) 1:=rfl
 have d:Steps stripMachine (L 1 (some false::l) []) (L 3 l []) 2:=by
  rw[left_cons]
  rfl
 have e:=rewind stripMachine 3 4 (fun _=>rfl) rfl x.reverse []
 simp only[reverse_reverse,length_reverse,append_nil] at e
 have h:=chain (chain (chain (chain a b) c) d) e
 unfold BindTM.Clean
 rw[map_append]
 refine ⟨_,_,?_,h,rfl,rfl⟩
 omega
theorem strip_clean{ι:Type}(x:ι→Word):
  BindTM.PC (fun i=>x i++[false]) x:=by
 refine ⟨4,stripMachine,20,1,fun i=>?_⟩
 obtain ⟨k,z,hk,run,halt,tape⟩:=strip (x i)
 refine ⟨k,z,?_,run,halt,tape⟩
 simp only[pow_one,length_append,length_cons,length_nil]
 omega
end Gap.Skip
namespace Gap
open BindTM
theorem combine{s r:ℕ}{M:Machine s}{N:Machine r}{x y z:List (Option Bool)}
  {i j t:ℕ} (h:Run M x y i) (g:Run N y z j) (ht:j+(i+1)≤t):
  Run (join M N) x z t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init y:Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init y) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),liftC (inr s) v,htime,?_,?_,hz⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init x:Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
theorem surround{s:ℕ}{M:Machine s}(x v w:Word)(t:ℕ)
  (h:Clean M (Skip.pack x) v t) (hw:w≠[]):
  Clean (join (join Skip.machine M) Close.machine)
   (Skip.pack x++field (2*t)++w) (v++w)
   (50*((Skip.pack x++field (2*t)++w).length+1)^2):=by
 obtain ⟨d,hd,bd,step⟩:=splice M _ _ w t (2*t+1) h le_rfl
 have prep:=combine (Skip.prep x (2*t) w) step le_rfl
 apply combine prep (Close.tight v w d hw hd)
 let D:=(Skip.pack x++field (2*t)++w).length+1
 have len:D=2*x.length+1+(2*t+1)+w.length+1:=by
  simp only[D,length_append,Skip.length,Lang.markLen]
 have hv:=CB.output_bound M _ _ _ (forget h)
 rw[Skip.length] at hv bd
 have prod:=Nat.mul_le_mul (show d≤2*D by omega) (show 5*v.length+6≤8*D by omega)
 rw[show 2*D*(8*D)=16*D^2 by ring] at prod
 have hD:D≤D^2:=by rw[pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
 change _≤50*D^2
 omega
variable {ι:Type}
theorem framed{x y:ι→Word}(h:PC x y)(w:ι→Word)(hw:∀i,w i≠[]):
  ∃a p:ℕ,PC (fun i=>Skip.pack (x i)++
   field (2*(a*((Skip.pack (x i)).length+1)^p))++w i) (fun i=>y i++w i):=by
 have read:PC (fun i=>Skip.pack (x i)) x:=
  seqC (Skip.strip_clean (fun i=>PairCodec.pack (x i))) (PairCodec.decode_family x)
 obtain ⟨s,M,a,p,H⟩:=seqC read h
 exact ⟨a,p,_,_,50,2,fun i=>surround _ _ _ _ (H i) (hw i)⟩
end Gap
namespace Gap
open BindTM LoopTM Lang
variable {ι:Type}
theorem rotate(m:ι→ℕ)(w:ι→Word):
  PC (fun j=>field (m j)++w j) (fun j=>w j++field (m j)):=by
 let x:=fun j t=>w j++List.replicate t true
 have h:PC (fun j=>field (m j)++w j) (fun j=>x j (m j)):=by
  have init:∀j,x j 0=w j:=by intro j; simp[x]
  suffices h:PC (fun j=>field (m j)++x j 0) (fun j=>x j (m j)) by
   simpa only[init] using h
  apply countDn m x
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[x,length_append,length_replicate,one_mul,pow_one]
   omega
  ·simpa only[x,nil_append,List.replicate_succ',append_assoc] using
    CG.clean_wrap
     (fun e:Edge m=>field (m e.val.1-e.val.2)++x e.val.1 e.val.2) [] [true]
 simpa only[x,field,nil_append,append_assoc] using
  seqC h (CG.clean_wrap (fun j=>x j (m j)) [] [false])
theorem layout(x w:ι→Word)(a p:ℕ):
  PC (fun i=>field (x i).length++(x i++w i))
   (fun i=>Skip.pack (x i)++field (2*(a*((Skip.pack (x i)).length+1)^p))++w i):=by
 let u (i:ι):=field (x i).length++(x i++w i)
 let m (i:ι):=2*(a*((Skip.pack (x i)).length+1)^p)
 let l (i:ι):=[m i,(w i).length]
 let clock (v:Env):=2*(a*(2*read 1 v+1+1)^p)
 let extra (v:Env):=read 0 v-read 1 v-(read 1 v+1)
 have hc:Num clock:=
  (Num.const 2).mul ((Num.const a).mul
   (((((Num.const 2).mul (.var 1)).add (.const 1)).add (.const 1)).pow p))
 have he:Num extra:=
  ((Num.var 0).sub (.var 1)).sub ((Num.var 1).add (.const 1))
 have setup:PC u (fun i=>field (x i).length++((l i).flatMap field++(x i++w i))):=by
  refine seqC (Head.mark u) ?_
  have h:=regs 2 (fun i=>[(u i).length,(x i).length]) (fun _=>rfl)
   (fun i=>x i++w i) [read 1,clock,extra] (by
    intro g hg
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    ·exact .var 1
    ·exact hc
    ·exact he)
  have ec (i:ι):clock [(u i).length,(x i).length]=m i:=by
   rw[show m i=2*(a*((Skip.pack (x i)).length+1)^p) by rfl,Skip.length]
   rfl
  have ew (i:ι):extra [(u i).length,(x i).length]=(w i).length:=by
   change (u i).length-(x i).length-((x i).length+1)=_
   simp only[u,length_append,markLen]
   omega
  have er (i:ι):read 1 [(u i).length,(x i).length]=(x i).length:=rfl
  simp only[map_cons,map_nil,ec,ew,er] at h
  simpa only[l,enc,flatMap_cons,flatMap_nil,append_nil,append_assoc,u] using h
 have move:=walk 2 l (fun _=>rfl) x w (fun b=>[true,b])
 have finish:=CG.clean_wrap
  (fun i=>(l i).flatMap field++(w i++(x i).flatMap (fun b=>[true,b]))) [] [false]
 have mid:PC u
   (fun i=>field (m i)++(field (w i).length++(w i++Skip.pack (x i)))):=by
  simpa only[l,Skip.pack,nil_append,flatMap_cons,flatMap_nil,
   append_nil,append_assoc] using seqC setup (seqC move finish)
 have turn:=rotate m (fun i=>field (w i).length++(w i++Skip.pack (x i)))
 have last:=walk 0 (fun _=>[]) (fun _=>rfl) w
  (fun i=>Skip.pack (x i)++field (m i)) (fun b=>[b])
 simp only[append_assoc] at turn
 simpa only[u,m,flatMap_nil,nil_append,append_assoc,List.flatMap_singleton']
  using seqC (seqC mid turn) last
end Gap
namespace Gap
open BindTM Lang
variable {ι:Type}
theorem right{x y:ι→Word}(h:PC x y)(w:ι→Word):
  PC (fun i=>field (x i).length++(x i++w i)) (fun i=>y i++w i):=by
 obtain ⟨a,p,run⟩:=framed h (fun i=>w i++[false]) (by simp)
 have first:=CG.clean_wrap (fun i=>field (x i).length++(x i++w i)) [] [false]
 have put:=layout x (fun i=>w i++[false]) a p
 have last:=Skip.strip_clean (fun i=>y i++w i)
 simp only[nil_append,append_assoc] at first last
 exact seqC first (seqC put (seqC run last))
theorem swap(u v:ι→Word):
  PC (fun i=>field (u i).length++(u i++v i))
   (fun i=>field (v i).length++(v i++u i)):=by
 let n:=fun i=>(u i).length
 let z:=fun i=>field (n i)++(u i++v i)
 let r:=fun i=>[(z i).length,n i]
 have g:=regs 2 r (fun _=>rfl) (fun i=>u i++v i)
  [read 1,fun a=>read 0 a-(2*read 1 a+1)] (by
   simp only[List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
   exact ⟨.var 1,.sub (.var 0) (.add (.mul (.const 2) (.var 1)) (.const 1))⟩)
 have h (i:ι):(z i).length-(2*n i+1)=(v i).length:=by
  simp only[z,n,length_append,markLen]
  omega
 change PC (fun i=>enc [(z i).length,n i] (u i++v i))
  (fun i=>enc [n i,(z i).length-(2*n i+1)] (u i++v i)) at g
 have go:=walk 1 (fun i=>[(v i).length]) (fun _=>rfl) u v (fun b=>[b])
 simp only[h,enc,flatMap_cons,flatMap_nil,append_nil,append_assoc] at g go
 have one (w:Word):w.flatMap (fun b=>[b])=w:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,singleton_append]
 simp only[one] at go
 exact seqC (Head.mark z) (seqC g go)
theorem mapped(x:ι→Word)(f:Bool→Bool):
  PC x (fun i=>(x i).map f):=by
 have hh (w:Word):w.flatMap (fun b=>[f b])=w.map f:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,singleton_append,
   map_cons,map_nil]
 have hw:=walk 0 (fun _=>[]) (fun _=>rfl) x (fun _=>[]) (fun b=>[f b])
 simp only[hh,flatMap_nil,nil_append,append_nil] at hw
 exact seqC (Head.mark x) hw
theorem pair(x y z:ι→Word)(f:Bool→Bool)
  (hy:PolyTransduces x y) (hz:PolyTransduces (fun i=>(x i).map f) z):
  PolyTransduces x (fun i=>field (y i).length++y i++z i):=by
 have zclean:=seqC (mapped x f) (PairSim.clean hz)
 have one:=right (seqC zclean (Head.mark z)) x
 have two:=right (seqC (PairSim.clean hy) (Head.mark y)) z
 have copy:=Dup.dup x
 simp only[append_assoc] at one copy
 obtain ⟨s,M,c,k,run⟩:=seqC copy (seqC one (seqC (swap z x) two))
 exact ⟨s,M,c,k,fun i=>forget (run i)⟩
end Gap
namespace ClassicalBridge
theorem describe{G:ℕ→Type}(F:∀n,Program G n)
  (enc:∀{w},G w→Word) (h:Uniform F enc):
  PolyTransduces id (fun x:Word=>field x.length++x++(F x.length).code enc):=by
 have copy:PolyTransduces (id:Word→Word) id:=by
  obtain ⟨s,M,c,k,run⟩:=Lang.ignoreStep (id:Word→Word)
  exact ⟨s,M,c,k,fun i=>BindTM.forget (run i)⟩
 apply Gap.pair id id (fun x:Word=>(F x.length).code enc) (fun _=>true) copy
 obtain ⟨s,M,c,k,generate⟩:=h
 refine ⟨s,M,c,k,fun x=>?_⟩
 simpa only[id_eq,List.map_const'] using generate x.length
end ClassicalBridge

namespace Heisenberg
open PEqualBQP PEqualBQP.UniformLanguages

def IsHC {w : ℕ} (g : QGate w) : Prop :=
  (∃ q : Fin w, g = QGate.H q) ∨ (∃ c t : Fin w, g = QGate.CNOT c t)

def signBit (b : Fin 2) : ℂ := if b = 0 then 1 else -1

theorem signBit_add (a b : Fin 2) : signBit (a + b) = signBit a * signBit b := by
  fin_cases a <;> fin_cases b <;> simp [signBit]

def bitDot {w : ℕ} (u v : Bits w) : Fin 2 := ∑ j : Fin w, u j * v j

def pauli {w : ℕ} (s : Fin 2) (a b : Bits w) : Op w :=
  Matrix.of fun x y => if x = y + a then signBit (s + bitDot b y) else 0

structure PState (w : ℕ) where
  s : Fin 2
  a : Bits w
  b : Bits w

def stepGate {w : ℕ} (g : QGate w) (st : PState w) : PState w :=
  match g with
  | .H q =>
    ⟨st.s + st.a q * st.b q,
     Function.update st.a q (st.b q),
     Function.update st.b q (st.a q)⟩
  | .CNOT c t =>
    if c = t then st
    else
      ⟨st.s,
       Function.update st.a t (st.a t + st.a c),
       Function.update st.b c (st.b c + st.b t)⟩
  | _ => st

def evalBack {w : ℕ} (gs : List (QGate w)) (st : PState w) : PState w :=
  gs.foldr stepGate st

theorem evalBack_eq_foldl_reverse {w : ℕ} (gs : List (QGate w)) (st : PState w) :
    evalBack gs st = gs.reverse.foldl (fun acc g => stepGate g acc) st := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalBack, List.foldr_cons, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    exact congrArg (stepGate g) ih

def initState {w : ℕ} (out : Fin w) : PState w :=
  ⟨0, 0, fun j => if j = out then 1 else 0⟩

def decideHC (F : ∀ n, Program QGate n) (x : Word) : Bool :=
  let C := F x.length
  let st := evalBack C.gates (initState C.output)
  decide (st.s + bitDot st.b (initial x C.ancillas) = 1)

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> rfl

private theorem bits_add_self {w : ℕ} (x : Bits w) : x + x = 0 := by
  funext j
  exact fin2_add_self (x j)

private theorem sqrt2_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sqrt2_sq, one_div]

private theorem matH_eq_signBit (i j : Fin 2) :
    matH i j = signBit (i * j) * (Real.sqrt 2 : ℂ)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp [matH, signBit, div_eq_mul_inv]

private theorem matH_conjTranspose : matH.conjTranspose = matH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.conjTranspose, div_eq_mul_inv]

private theorem onQubit_conjTranspose {w : ℕ} (q : Fin w) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose = U) : (onQubit q U).conjTranspose = onQubit q U := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onQubit, Matrix.of_apply]
  have hiff : (∀ j, j ≠ q → y j = x j) ↔ (∀ j, j ≠ q → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy]
    have hEntry := congrFun (congrFun hU (x q)) (y q)
    simpa only [Matrix.conjTranspose_apply] using hEntry
  · have hyx : ¬ ∀ j, j ≠ q → y j = x j := fun h => hxy (hiff.mp h)
    simp [hxy, hyx]

private theorem mul_pauli {w : ℕ} (A : Op w) (s : Fin 2) (a b : Bits w) (x v : Bits w) :
    (A * pauli s a b) x v = A x (v + a) * signBit (s + bitDot b v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (v + a)]
  · simp [pauli]
  · intro u _ hu
    simp [pauli, hu]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem sum_bits_eq_update {w : ℕ} (q : Fin w) (y : Bits w) (f : Bits w → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = y j) → f z = 0) :
    ∑ z : Bits w, f z = f (Function.update y q 0) + f (Function.update y q 1) := by
  have hne : Function.update y q 0 ≠ Function.update y q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update y q 0, Function.update y q 1} : Finset (Bits w)))]
  · exact Finset.sum_pair hne
  · intro z _ hznot
    apply hf z
    intro hz
    have hzeq : z = Function.update y q (z q) := by
      funext j
      by_cases hj : j = q
      · subst hj; simp
      · simp [hj, hz j hj]
    rcases fin2_cases (z q) with h0 | h1
    · rw [h0] at hzeq; exact hznot (by rw [hzeq]; simp)
    · rw [h1] at hzeq; exact hznot (by rw [hzeq]; simp)

private theorem bitDot_update_right {w : ℕ} (b y : Bits w) (q : Fin w) (k : Fin 2) :
    bitDot b (Function.update y q k) = b q * k + ∑ j ∈ Finset.univ.erase q, b j * y j := by
  unfold bitDot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem bitDot_update_left {w : ℕ} (b y : Bits w) (q : Fin w) (k : Fin 2) :
    bitDot (Function.update b q k) y = k * y q + ∑ j ∈ Finset.univ.erase q, b j * y j := by
  unfold bitDot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem hadamard_scalar (xq yq aq bq : Fin 2) :
    matH xq (0 + aq) * signBit (bq * 0) * matH 0 yq +
    matH xq (1 + aq) * signBit (bq * 1) * matH 1 yq =
      if xq = yq + bq then signBit (aq * bq + aq * yq) else 0 := by
  have hstep : ∀ a b c : ℂ,
      (a * (Real.sqrt 2 : ℂ)⁻¹) * b * (c * (Real.sqrt 2 : ℂ)⁻¹) = (a * b * c) * (1 / 2) := by
    intro a b c
    calc (a * (Real.sqrt 2 : ℂ)⁻¹) * b * (c * (Real.sqrt 2 : ℂ)⁻¹)
        = (a * b * c) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = (a * b * c) * (1 / 2) := by rw [inv_sqrt2_mul]
  fin_cases xq <;> fin_cases yq <;> fin_cases aq <;> fin_cases bq <;>
    simp only [matH_eq_signBit, hstep, signBit, Fin.isValue] <;> norm_num

theorem conj_H {w : ℕ} (q : Fin w) (st : PState w) :
    (QGate.H q).mat.conjTranspose * pauli st.s st.a st.b * (QGate.H q).mat =
      pauli (stepGate (.H q) st).s (stepGate (.H q) st).a (stepGate (.H q) st).b := by
  have hH : (QGate.H q).mat = onQubit q matH := rfl
  rw [hH, onQubit_conjTranspose q matH matH_conjTranspose]
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [mul_pauli]
  simp only [stepGate, pauli, Matrix.of_apply]
  have hf1 : ∀ a b c : Fin 2, a + (b + c) = (a + c) + b := by decide
  have hf2 : ∀ a b c d : Fin 2, (a + b) + (c + d) = (a + d) + (b + c) := by decide
  by_cases hrest : ∀ j, j ≠ q → x j = y j + st.a j
  · rw [sum_bits_eq_update q y]
    · have h0y : ∀ j, j ≠ q → Function.update y q 0 j = y j := fun j hj => by simp [hj]
      have h1y : ∀ j, j ≠ q → Function.update y q 1 j = y j := fun j hj => by simp [hj]
      have h0x : ∀ j, j ≠ q → x j = Function.update y q 0 j + st.a j := fun j hj => by
        simp [hj, hrest j hj]
      have h1x : ∀ j, j ≠ q → x j = Function.update y q 1 j + st.a j := fun j hj => by
        simp [hj, hrest j hj]
      simp only [onQubit, Matrix.of_apply, Pi.add_apply, ite_eq_left h0y, ite_eq_left h1y,
        ite_eq_left h0x, ite_eq_left h1x, Function.update_self]
      let rest : Fin 2 := ∑ j ∈ Finset.univ.erase q, st.b j * y j
      have hd0 : st.s + bitDot st.b (Function.update y q 0) = (st.s + rest) + st.b q * 0 := by
        rw [bitDot_update_right]; exact hf1 _ _ _
      have hd1 : st.s + bitDot st.b (Function.update y q 1) = (st.s + rest) + st.b q * 1 := by
        rw [bitDot_update_right]; exact hf1 _ _ _
      have hdb : (st.s + st.a q * st.b q) + bitDot (Function.update st.b q (st.a q)) y =
          (st.s + rest) + (st.a q * st.b q + st.a q * y q) := by
        rw [bitDot_update_left]; exact hf2 _ _ _ _
      rw [hd0, hd1, hdb, signBit_add (st.s + rest), signBit_add (st.s + rest), signBit_add (st.s + rest)]
      have hpull :
          matH (x q) (0 + st.a q) * (signBit (st.s + rest) * signBit (st.b q * 0)) * matH 0 (y q) +
          matH (x q) (1 + st.a q) * (signBit (st.s + rest) * signBit (st.b q * 1)) * matH 1 (y q) =
          signBit (st.s + rest) *
            (matH (x q) (0 + st.a q) * signBit (st.b q * 0) * matH 0 (y q) +
             matH (x q) (1 + st.a q) * signBit (st.b q * 1) * matH 1 (y q)) := by ring
      rw [hpull, hadamard_scalar]
      have hEq : (x = y + Function.update st.a q (st.b q)) ↔ x q = y q + st.b q := by
        constructor
        · intro h
          have hq := congrFun h q
          simpa using hq
        · intro hq
          funext j
          by_cases hj : j = q
          · subst hj; simpa using hq
          · simp [hj, hrest j hj]
      by_cases hxq : x q = y q + st.b q
      · rw [ite_eq_left hxq]
        simp only [hEq.mpr hxq, ite_true]
      · rw [ite_eq_right hxq, mul_zero]
        simp only [mt hEq.mp hxq, ite_false]
    · intro v hv
      simp [onQubit, hv]
  · have hne : x ≠ y + Function.update st.a q (st.b q) := by
      intro h
      apply hrest
      intro j hj
      have := congrFun h j
      simpa [hj] using this
    simp only [hne, ite_false]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hvy : ∀ j, j ≠ q → v j = y j
    · have hxv : ¬ ∀ j, j ≠ q → x j = v j + st.a j := by
        intro h
        apply hrest
        intro j hj
        have h1 := h j hj
        rw [hvy j hj] at h1
        exact h1
      simp [onQubit, hxv]
    · simp [onQubit, hvy]

private def cxMap {w : ℕ} (c t : Fin w) (x : Bits w) : Bits w :=
  Function.update x t (x t + x c)

private theorem cxMap_involutive {w : ℕ} {c t : Fin w} (hct : c ≠ t) (x : Bits w) :
    cxMap c t (cxMap c t x) = x := by
  funext j
  by_cases hj : j = t
  · subst hj
    simp only [cxMap, Function.update_self, Function.update_of_ne hct]
    rw [add_assoc, fin2_add_self, add_zero]
  · simp [cxMap, hj]

private theorem cxMap_add {w : ℕ} (c t : Fin w) (x y : Bits w) :
    cxMap c t (x + y) = cxMap c t x + cxMap c t y := by
  have hfin : ∀ a b c d : Fin 2, (a + b) + (c + d) = (a + c) + (b + d) := by decide
  funext j
  by_cases hj : j = t
  · subst hj
    simp only [cxMap, Pi.add_apply, Function.update_self]
    exact hfin _ _ _ _
  · simp [cxMap, hj]

private theorem bitDot_cxMap {w : ℕ} (c t : Fin w) (b y : Bits w) :
    bitDot b (cxMap c t y) = bitDot (Function.update b c (b c + b t)) y := by
  have hf1 : ∀ a b c d : Fin 2, a * (b + c) + d = a * c + (a * b + d) := by decide
  have hf2 : ∀ a b c d : Fin 2, (a + b) * c + d = b * c + (a * c + d) := by decide
  have h1 : bitDot b (cxMap c t y) = b t * y c + bitDot b y := by
    rw [cxMap, bitDot_update_right]
    have hsplit : bitDot b y = b t * y t + ∑ j ∈ Finset.univ.erase t, b j * y j := by
      unfold bitDot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    rw [hsplit]
    exact hf1 _ _ _ _
  have h2 : bitDot (Function.update b c (b c + b t)) y = b t * y c + bitDot b y := by
    rw [bitDot_update_left]
    have hsplit : bitDot b y = b c * y c + ∑ j ∈ Finset.univ.erase c, b j * y j := by
      unfold bitDot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    rw [hsplit]
    exact hf2 _ _ _ _
  rw [h1, h2]

private theorem controlled_matX_eq {w : ℕ} {c t : Fin w} (hct : c ≠ t) :
    controlled c t matX = Matrix.of fun x y => if y = cxMap c t x then 1 else 0 := by
  ext x y
  simp only [controlled, Matrix.of_apply, ite_eq_right hct]
  by_cases hxc : x c = 0
  · simp only [ite_eq_left hxc]
    have hfx : cxMap c t x = x := by
      funext j
      by_cases hj : j = t <;> simp [cxMap, hj, hxc]
    simp only [hfx, eq_comm]
  · have hxc1 : x c = 1 := by
      rcases fin2_cases (x c) with h0 | h1
      · exact absurd h0 hxc
      · exact h1
    simp only [ite_eq_right hxc]
    have hmatX : ∀ a b : Fin 2, matX a b = if b = a + 1 then 1 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> rfl
    have heq : y = cxMap c t x ↔ (∀ j, j ≠ t → x j = y j) ∧ y t = x t + 1 := by
      constructor
      · rintro rfl
        exact ⟨fun j hj => by simp [cxMap, hj], by simp [cxMap, hxc1]⟩
      · rintro ⟨hoff, hat⟩
        funext j
        by_cases hj : j = t
        · subst hj; simp [cxMap, hxc1, hat]
        · simp [cxMap, hj, hoff j hj]
    simp only [hmatX, heq, ite_and]

private theorem controlled_matX_conjTranspose {w : ℕ} (c t : Fin w) :
    (controlled c t matX).conjTranspose = controlled c t matX := by
  by_cases hct : c = t
  · have h1 : controlled c t matX = 1 := by
      ext x y; simp [controlled, hct, Matrix.one_apply]
    rw [h1, Matrix.conjTranspose_one]
  · rw [controlled_matX_eq hct]
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : x = cxMap c t y ↔ y = cxMap c t x :=
      ⟨fun h => by rw [h, cxMap_involutive hct], fun h => by rw [h, cxMap_involutive hct]⟩
    by_cases h : y = cxMap c t x
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), star_one]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), star_zero]

theorem conj_CNOT {w : ℕ} (c t : Fin w) (st : PState w) :
    (QGate.CNOT c t).mat.conjTranspose * pauli st.s st.a st.b * (QGate.CNOT c t).mat =
      pauli (stepGate (.CNOT c t) st).s (stepGate (.CNOT c t) st).a (stepGate (.CNOT c t) st).b := by
  have hC : (QGate.CNOT c t).mat = controlled c t matX := rfl
  rw [hC, controlled_matX_conjTranspose]
  by_cases hct : c = t
  · have h1 : controlled c t matX = 1 := by
      ext x y; simp [controlled, hct, Matrix.one_apply]
    rw [h1, one_mul, mul_one]
    simp [stepGate, hct]
  · rw [controlled_matX_eq hct]
    ext x y
    rw [Matrix.mul_apply]
    simp_rw [mul_pauli]
    simp only [Matrix.of_apply, stepGate, ite_eq_right hct, pauli]
    rw [Finset.sum_eq_single (cxMap c t y)]
    · have hyy : y = cxMap c t (cxMap c t y) := (cxMap_involutive hct y).symm
      rw [ite_eq_left hyy, mul_one, bitDot_cxMap]
      have hiff : cxMap c t y + st.a = cxMap c t x ↔ x = y + cxMap c t st.a := by
        constructor
        · intro h
          have := congrArg (cxMap c t) h
          rw [cxMap_add, cxMap_involutive hct, cxMap_involutive hct] at this
          exact this.symm
        · rintro rfl
          rw [cxMap_add, cxMap_involutive hct]
      by_cases h : x = y + cxMap c t st.a
      · rw [ite_eq_left (hiff.mpr h), one_mul]
        change signBit (st.s + bitDot (Function.update st.b c (st.b c + st.b t)) y) =
          if x = y + cxMap c t st.a then _ else 0
        rw [ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), zero_mul]
        change 0 = if x = y + cxMap c t st.a then _ else 0
        rw [ite_eq_right h]
    · intro v _ hv
      have hne : y ≠ cxMap c t v := fun h => hv (by rw [h, cxMap_involutive hct])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem conj_stepGate {w : ℕ} (g : QGate w) (hg : IsHC g) (st : PState w) :
    g.mat.conjTranspose * pauli st.s st.a st.b * g.mat =
      pauli (stepGate g st).s (stepGate g st).a (stepGate g st).b := by
  rcases hg with ⟨q, rfl⟩ | ⟨c, t, rfl⟩
  · exact conj_H q st
  · exact conj_CNOT c t st

private theorem expect_mulVec {w : ℕ} (U P : Op w) (v : Amp w) :
    dotProduct (star (U.mulVec v)) (P.mulVec (U.mulVec v)) =
      dotProduct (star v) ((U.conjTranspose * P * U).mulVec v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem expect_runQ {w : ℕ} (gs : List (QGate w)) (hgs : ∀ g ∈ gs, IsHC g)
    (ψ : Amp w) (st : PState w) :
    dotProduct (star (runQ gs ψ)) ((pauli st.s st.a st.b).mulVec (runQ gs ψ)) =
      dotProduct (star ψ) ((pauli (evalBack gs st).s (evalBack gs st).a (evalBack gs st).b).mulVec ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change dotProduct (star (runQ gs (g.mat.mulVec ψ)))
      ((pauli st.s st.a st.b).mulVec (runQ gs (g.mat.mulVec ψ))) = _
    rw [ih (fun h hh => hgs h (List.mem_cons_of_mem _ hh)) (g.mat.mulVec ψ)]
    rw [expect_mulVec, conj_stepGate g (hgs g List.mem_cons_self)]
    rfl

theorem expect_init {w : ℕ} (out : Fin w) (ψ : Amp w)
    (hnorm : ∑ y : Bits w, Complex.normSq (ψ y) = 1) :
    dotProduct (star ψ) ((pauli (initState out).s (initState out).a (initState out).b).mulVec ψ) =
      ((1 - 2 * probOne out ψ : ℝ) : ℂ) := by
  have hbit : ∀ y : Bits w, bitDot (initState out).b y = y out := by
    intro y
    unfold bitDot initState
    rw [Finset.sum_eq_single out]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : ∀ x : Bits w,
      (pauli (initState out).s (initState out).a (initState out).b).mulVec ψ x =
        signBit (x out) * ψ x := by
    intro x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [pauli, Matrix.of_apply, hbit]
      simp [initState]
    · intro y _ hy
      have hne : x ≠ y := Ne.symm hy
      simp [pauli, initState, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot :
      dotProduct (star ψ) ((pauli (initState out).s (initState out).a (initState out).b).mulVec ψ) =
      ∑ x : Bits w, ((if x out = 1 then -Complex.normSq (ψ x) else Complex.normSq (ψ x) : ℝ) : ℂ) := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro x _
    rw [hmul x]
    have hnormx : star ψ x * ψ x = (Complex.normSq (ψ x) : ℂ) := by
      rw [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    rcases fin2_cases (x out) with h0 | h1
    · simp only [h0, signBit, ite_true, one_mul, (by decide : (0 : Fin 2) ≠ 1), ite_false]
      exact hnormx
    · simp only [h1, signBit, (by decide : (1 : Fin 2) ≠ 0), ite_false, ite_true,
        neg_mul, one_mul, mul_neg, Complex.ofReal_neg]
      rw [hnormx]
  rw [hdot, ← Complex.ofReal_sum]
  congr 1
  have hsplit :
      (∑ x : Bits w, if x out = 1 then -Complex.normSq (ψ x) else Complex.normSq (ψ x)) =
      (∑ x : Bits w, Complex.normSq (ψ x)) -
      2 * (∑ x : Bits w, if x out = 1 then Complex.normSq (ψ x) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [hsplit, hnorm]
  rfl

theorem expect_ket {w : ℕ} (x0 : Bits w) (st : PState w) :
    dotProduct (star (ket x0)) ((pauli st.s st.a st.b).mulVec (ket x0)) =
      if st.a = 0 then signBit (st.s + bitDot st.b x0) else 0 := by
  have hmul : ∀ x : Bits w, (pauli st.s st.a st.b).mulVec (ket x0) x = pauli st.s st.a st.b x x0 := by
    intro x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x0]
    · simp [ket]
    · intro y _ hy; simp [ket, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [dotProduct, Finset.sum_eq_single x0]
  · rw [hmul x0]
    simp only [Pi.star_apply, ket, ite_true, star_one, one_mul, pauli, Matrix.of_apply]
    have hiff : x0 = x0 + st.a ↔ st.a = 0 := by
      constructor
      · intro h
        have := congrArg (fun z => x0 + z) h
        simp only [← add_assoc, bits_add_self, zero_add] at this
        exact this.symm
      · intro h; rw [h, add_zero]
    by_cases ha : st.a = 0
    · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
    · rw [ite_eq_right (mt hiff.mp ha), ite_eq_right ha]
  · intro x _ hx; simp [ket, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mem_iff_decideHC (L : DecisionLanguage) (F : ∀ n, Program QGate n)
    (hHC : ∀ n, ∀ g ∈ (F n).gates, IsHC g)
    (hAcc : ∀ x, (x ∈ L → (2 : ℝ) / 3 ≤ acceptance F x) ∧ (x ∉ L → acceptance F x ≤ (1 : ℝ) / 3)) :
    ∀ x, x ∈ L ↔ decideHC F x = true := by
  intro x
  let C := F x.length
  let x0 := initial x C.ancillas
  let st := evalBack C.gates (initState C.output)
  have hmass : ∑ y : Bits (x.length + C.ancillas), Complex.normSq (runQ C.gates (ket x0) y) = 1 := by
    rw [runQ_mass]
    classical
    simp [ket, apply_ite Complex.normSq]
  have heq : ((1 - 2 * acceptance F x : ℝ) : ℂ) =
      if st.a = 0 then signBit (st.s + bitDot st.b x0) else 0 := by
    have h1 := expect_init C.output (runQ C.gates (ket x0)) hmass
    have h2 := expect_runQ C.gates (hHC x.length) (ket x0) (initState C.output)
    have h3 := expect_ket x0 st
    change ((1 - 2 * probOne C.output (runQ C.gates (ket x0)) : ℝ) : ℂ) = _
    rw [← h1, h2]
    exact h3
  by_cases ha : st.a = 0
  · rw [ite_eq_left ha] at heq
    have hreal : (1 : ℝ) - 2 * acceptance F x =
        if st.s + bitDot st.b x0 = 0 then 1 else -1 := by
      apply Complex.ofReal_injective
      rw [heq]
      unfold signBit
      split_ifs <;> simp
    have hdec : decideHC F x = decide (st.s + bitDot st.b x0 = 1) := rfl
    rw [hdec, decide_eq_true_iff]
    rcases fin2_cases (st.s + bitDot st.b x0) with h0 | h1
    · simp only [h0, ite_true] at hreal
      have hacc0 : acceptance F x = 0 := by linarith
      constructor
      · intro hx
        have := (hAcc x).1 hx
        linarith
      · intro h
        rw [h0] at h
        exact absurd h (by decide)
    · rw [h1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hreal
      have hacc1 : acceptance F x = 1 := by linarith
      constructor
      · intro _; exact h1
      · intro _
        by_contra hnot
        have := (hAcc x).2 hnot
        linarith
  · rw [ite_eq_right ha] at heq
    have hreal : (1 : ℝ) - 2 * acceptance F x = 0 := by
      apply Complex.ofReal_injective
      simpa using heq
    have hhalf : acceptance F x = 1 / 2 := by linarith
    exfalso
    by_cases hx : x ∈ L
    · have := (hAcc x).1 hx; linarith
    · have := (hAcc x).2 hx; linarith

end Heisenberg

namespace BitArray
open PEqualBQP PEqualBQP.UniformLanguages BindTM Lang

variable {ι : Type}

theorem fieldHead (n : ℕ) (x : Word) : (field n ++ x).head? = some true ↔ 0 < n := by
  cases n with
  | zero => simp [field]
  | succ n => simp [field, List.replicate_succ]

def spanAt (off : ℕ) : ℕ → Env → ℕ
  | 0, _ => 0
  | d + 1, v => Lang.read off v + 1 + spanAt (off + 1) d v

theorem spanAt_num (off d : ℕ) : Num (spanAt off d) := by
  induction d generalizing off with
  | zero => exact Num.const 0
  | succ d ih => exact ((Num.var off).add (.const 1)).add (ih (off + 1))

theorem spanAt_length (p l : Env) :
    spanAt p.length l.length (p ++ l) = (l.flatMap field).length := by
  induction l generalizing p with
  | nil => rfl
  | cons n l ih =>
    simp only [List.length_cons, spanAt, flatMap_cons, length_append, markLen]
    have hread : Lang.read p.length (p ++ n :: l) = n := by
      simp [Lang.read]
    have hrec : spanAt (p.length + 1) l.length (p ++ n :: l) = (l.flatMap field).length := by
      have h := ih (p ++ [n])
      simpa only [length_append, List.length_singleton, append_assoc, singleton_append] using h
    rw [hread, hrec]

def keep (d : ℕ) := (List.range d).map (fun j => Lang.read (j + 1))

theorem keep_tail (l : Env) (n : ℕ) :
    (keep l.length).map (fun f => f (n :: l)) = l := by
  apply List.ext_getElem
  · simp [keep]
  · intro k hk hk'
    simp only [keep, List.getElem_map, List.getElem_range]
    change (l[k]?).getD 0 = _
    rw [List.getElem?_eq_getElem hk']
    rfl

theorem rotate (d : ℕ) (l : ι → Env) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) :
    PC (fun i => field (u i).length ++ enc (l i) (u i ++ v i))
      (fun i => enc (l i) (v i ++ u i)) := by
  have single (w : Word) : w.flatMap (fun b => [b]) = w := by
    induction w <;> simp_all
  simpa only [single, enc] using Gap.walk d l hl u v (fun b => [b])

theorem seek (d : ℕ) (l : ι → Env) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) :
    PC (fun i => field (v i).length ++ enc (l i) (u i ++ v i))
      (fun i => field (v i).length ++ enc (l i) (v i ++ u i)) := by
  let r := fun i => (v i).length :: l i
  have hr (i : ι) : (r i).length = d + 1 := by simp [r, hl]
  let w := fun i => u i ++ v i
  let x := fun i => enc (r i) (w i)
  let z := fun i => (x i).length :: r i
  let f := fun p : Env => Lang.read 0 p - spanAt 1 (d + 1) p - Lang.read 1 p
  have hf : Num f := ((Num.var 0).sub (spanAt_num 1 (d + 1))).sub (.var 1)
  have hf' (i : ι) : f (z i) = (u i).length := by
    change (x i).length - spanAt 1 (d + 1) ([(x i).length] ++ r i) - (v i).length = _
    rw [← hr i]
    have hsp := spanAt_length [(x i).length] (r i)
    simp only [List.length_singleton] at hsp
    rw [hsp]
    simp only [x, enc, w, length_append]
    omega
  have hk (i : ι) : (keep (d + 1)).map (fun g => g (z i)) = r i := by
    rw [← hr i]
    exact keep_tail _ _
  have transform := Gap.regs (d + 2) z (fun i => by simp [z, hr]) w (f :: keep (d + 1)) (by
    intro g hg
    rcases List.mem_cons.mp hg with h | h
    · exact h.symm ▸ hf
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact Num.var _)
  simp only [map_cons, hf', hk, enc, flatMap_cons, append_assoc] at transform
  have a : PC x (fun i => field (u i).length ++ x i) := by
    refine seqC (Gap.Head.mark x) ?_
    simpa only [z, x, enc, flatMap_cons, append_assoc] using transform
  simpa only [x, w, r, enc, flatMap_cons, append_assoc] using
    seqC a (rotate (d + 1) r hr u v)

private theorem save (b : ι → Bool) (x y : ι → Word) (h : PC x y) :
    PC (fun i => b i :: x i) (fun i => field (b i).toNat ++ y i) := by
  obtain ⟨s, M, c, k, run⟩ := h
  have branch {J : Type} (j : J → ι) (a : Bool) (ha : ∀ i, b (j i) = a) :
      PC (fun i => b (j i) :: x (j i)) (fun i => field (b (j i)).toNat ++ y (j i)) := by
    simp only [ha]
    exact seqC (CondTM.remove_flag (fun _ => a) (fun i => x (j i)))
      (seqC ⟨s, M, c, k, fun i => run (j i)⟩ (pushConst a.toNat (fun i => y (j i))))
  refine CondTM.by_head _ _ ?_ ?_
  · exact branch Subtype.val true (fun i => Option.some.inj i.property)
  · exact branch Subtype.val false (fun i => Bool.eq_false_iff.mpr fun e =>
      i.property (congrArg some e))

theorem fetchRaw (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) (b : ι → Bool) :
    PC (fun i => field ((v i).length + 1) ++ enc (l i) (u i ++ b i :: v i))
      (fun i => field (b i).toNat ++ enc (l i) (u i ++ b i :: v i)) := by
  let t := fun i => b i :: v i
  let r := fun i => (t i).length :: l i
  have hr (i : ι) : (r i).length = d + 1 := by simp [r, hl]
  have peek := CondTM.peek (d + 1) r (fun i => t i ++ u i) hr
  simp only [r, flatMap_cons, append_assoc] at peek
  exact seqC (seek d l hl u t)
    (seqC peek (save b _ _ (rotate d l hl t u)))

theorem storeRaw (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) (b : ι → Bool) (c : Bool) :
    PC (fun i => field ((v i).length + 1) ++ enc (l i) (u i ++ b i :: v i))
      (fun i => enc (l i) (u i ++ c :: v i)) := by
  let r := fun i => ((v i).length + 1) :: l i
  have hr (i : ι) : (r i).length = d + 1 := by simp [r, hl]
  let rest := fun i => v i ++ u i
  have replace := seqC (Reg.delAt (d + 1) r hr b rest)
    (Reg.insAt (d + 1) r hr c rest)
  simp only [r, flatMap_cons, append_assoc] at replace
  exact seqC (seek d l hl u (fun i => b i :: v i))
    (seqC replace (rotate d l hl (fun i => c :: v i) u))

def bits {w : ℕ} (s : Bits w) : Word := List.ofFn (fun i => decide (s i = 1))

theorem bits_length {w : ℕ} (s : Bits w) : (bits s).length = w := List.length_ofFn

theorem bits_get {w : ℕ} (s : Bits w) (i : Fin w) :
    (bits s)[i.val]?.getD false = decide (s i = 1) := by
  rw [List.getElem?_eq_getElem (show i.val < (bits s).length by rw [bits_length]; exact i.isLt)]
  simp only [bits, List.getElem_ofFn, Option.getD_some]

private def leftSlice {n : ℕ} (u : Word) (s : Bits n) (a : Fin n) := u ++ (bits s).take a.val
private def rightSlice {n : ℕ} (s : Bits n) (a : Fin n) := (bits s).drop (a.val + 1)
private def bitAt {n : ℕ} (s : Bits n) (a : Fin n) := (bits s)[a.val]?.getD false

private theorem distance {n : ℕ} (s : Bits n) (a : Fin n) :
    (rightSlice s a).length + 1 = n - a.val := by
  rw [rightSlice, List.length_drop, bits_length]
  omega

private theorem split_bit {n : ℕ} (u : Word) (s : Bits n) (a : Fin n) :
    leftSlice u s a ++ bitAt s a :: rightSlice s a = u ++ bits s := by
  have h : a.val < (bits s).length := by rw [bits_length]; exact a.isLt
  rw [leftSlice, bitAt, rightSlice, append_assoc, List.getElem?_eq_getElem h, Option.getD_some,
    ← List.drop_eq_getElem_cons h, List.take_append_drop]

private theorem set_bit {n : ℕ} (u : Word) (s : Bits n) (a : Fin n) (c : Bool) :
    leftSlice u s a ++ c :: rightSlice s a = u ++ (bits s).set a.val c := by
  have h : a.val < (bits s).length := by rw [bits_length]; exact a.isLt
  rw [leftSlice, rightSlice, append_assoc, List.set_eq_take_append_cons_drop, ite_eq_left h]

theorem fetch (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) :
    PC (fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ bits (s i)))
      (fun i => field ((bits (s i))[(a i).val]?.getD false).toNat ++
        enc (l i) (u i ++ bits (s i))) := by
  have h := fetchRaw d l hl (fun i => leftSlice (u i) (s i) (a i))
    (fun i => rightSlice (s i) (a i)) (fun i => bitAt (s i) (a i))
  simp only [distance, split_bit] at h
  exact h

theorem store (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) (c : Bool) :
    PC (fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ bits (s i)))
      (fun i => enc (l i) (u i ++ (bits (s i)).set (a i).val c)) := by
  have h := storeRaw d l hl
    (fun i => leftSlice (u i) (s i) (a i)) (fun i => rightSlice (s i) (a i))
    (fun i => bitAt (s i) (a i)) c
  simp only [distance, split_bit] at h
  simpa only [set_bit] using h

theorem put (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) (c : ι → Bool) :
    PC (fun i => field (c i).toNat ++
        (field (w i - (a i).val) ++ enc (l i) (u i ++ bits (s i))))
      (fun i => enc (l i) (u i ++ (bits (s i)).set (a i).val (c i))) := by
  let x := fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ bits (s i))
  have branch {J : Type} (j : J → ι) (b : Bool) (h : ∀ i, c (j i) = b) :
      PC (fun i => field (c (j i)).toNat ++ x (j i))
        (fun i => enc (l (j i)) (u (j i) ++ (bits (s (j i))).set (a (j i)).val (c (j i)))) := by
    simp only [h]
    exact seqC (wipe (fun _ => b.toNat) (fun i => x (j i)))
      (store d (l ∘ j) (fun i => hl (j i)) (w ∘ j) (fun i => s (j i))
        (fun i => a (j i)) (u ∘ j) b)
  have flag (i : ι) : (field (c i).toNat ++ x i).head? = some true ↔ c i = true := by
    rw [fieldHead]
    cases c i <;> decide
  refine CondTM.by_head (fun i => field (c i).toNat ++ x i) _ ?_ ?_
  · exact branch Subtype.val true (fun i => (flag i.val).mp i.property)
  · exact branch Subtype.val false (fun i => Bool.eq_false_iff.mpr (mt (flag i.val).mpr i.property))

theorem moveInput (x w : ι → Word) :
    PC (fun i => field (x i).length ++ x i ++ w i)
      (fun i => field (x i).length ++ (w i ++ x i)) := by
  have h := Reg.copy 0 (fun _ => []) (fun _ => rfl)
    (fun i => (x i).length) (fun i => x i ++ w i)
  have g := Gap.walk 1 (fun i => [(x i).length]) (fun _ => rfl) x w (fun b => [b])
  simp only [flatMap_nil, nil_append, List.flatMap_singleton, List.flatMap_singleton'] at h g
  simpa only [append_assoc] using seqC h g

theorem zeros (a : ι → ℕ) (w : ι → Word) :
    PC (fun i => field (a i) ++ w i) (fun i => w i ++ List.replicate (a i) false) := by
  let z := fun i t => w i ++ List.replicate t false
  suffices h : PC (fun i => field (a i) ++ z i 0) (fun i => z i (a i)) by
    simpa only [z, List.replicate_zero, append_nil] using h
  apply countDn a z
  · refine ⟨1, 1, fun i j _ => ?_⟩
    simp only [z, length_append, length_replicate, one_mul, pow_one]
    omega
  · simpa only [z, nil_append, List.replicate_succ', append_assoc] using
      CG.clean_wrap
        (fun e : LoopTM.Edge a => field (a e.val.1 - e.val.2) ++ z e.val.1 e.val.2) [] [false]

end BitArray

namespace HCEval
open PEqualBQP PEqualBQP.UniformLanguages BindTM Lang LoopTM Heisenberg BitArray

variable {ι : Type}

def packState {w : ℕ} (x0 : Bits w) (st : PState w) : Bits (3 * w) := fun i =>
  if h1 : i.val < w then x0 ⟨i.val, h1⟩
  else if h2 : i.val < 2 * w then st.a ⟨i.val - w, by omega⟩
  else st.b ⟨i.val - 2 * w, by omega⟩

theorem decide_fin2_toNat (v : Fin 2) : (decide (v = 1)).toNat = v.val := by
  fin_cases v <;> rfl

theorem xor_nat (u v : Fin 2) : u.val + v.val - 2 * (u.val * v.val) = (u + v).val := by
  fin_cases u <;> fin_cases v <;> rfl

theorem xor_and_nat (u v w : Fin 2) :
    u.val + v.val * w.val - 2 * (u.val * (v.val * w.val)) = (u + v * w).val := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> rfl

theorem neq_nat {w : ℕ} (c t : Fin w) :
    1 - (1 - (c.val - t.val)) * (1 - (t.val - c.val)) = if c = t then 0 else 1 := by
  by_cases h : c = t
  · subst h; simp
  · have hne : c.val ≠ t.val := fun hv => h (Fin.ext hv)
    rw [ite_eq_right h]
    by_cases hlt : c.val < t.val
    · have h1 : 1 - (t.val - c.val) = 0 := by omega
      simp [h1]
    · have h1 : 1 - (c.val - t.val) = 0 := by omega
      simp [h1]

theorem cond_xor_nat {w : ℕ} (c t : Fin w) (u v : Fin 2) :
    let neq := 1 - (1 - (c.val - t.val)) * (1 - (t.val - c.val))
    u.val + neq * v.val - 2 * (u.val * (neq * v.val)) = (if c = t then u else u + v).val := by
  dsimp only
  rw [neq_nat c t]
  by_cases h : c = t
  · simp [h]
  · simp [h, xor_nat]

theorem bits_packState_init (x : Word) (anc : ℕ) :
    bits (packState (initial x anc) ⟨0, 0, 0⟩) =
      x ++ List.replicate (anc + 2 * (x.length + anc)) false := by
  apply List.ext_getElem
  · simp only [bits_length, length_append, length_replicate]
    omega
  · intro i hi hj
    simp only [bits, List.getElem_ofFn, packState]
    by_cases h1 : i < x.length
    · have hw : i < x.length + anc := by omega
      rw [List.getElem_append_left h1]
      simp [hw, initial, h1]
    · rw [List.getElem_append_right (Nat.le_of_not_gt h1), List.getElem_replicate]
      by_cases hw : i < x.length + anc
      · simp [hw, initial, h1]
      · by_cases hw2 : i < 2 * (x.length + anc)
        · simp [hw, hw2]
        · simp [hw, hw2]

theorem bits_packState_getX {w : ℕ} (x0 : Bits w) (st : PState w) (q : Fin w) :
    ((bits (packState x0 st))[q.val]?.getD false).toNat = (x0 q).val := by
  have h := bits_get (packState x0 st) ⟨q.val, by omega⟩
  simp only [packState, q.isLt, dite_true, Fin.eta] at h
  rw [h, decide_fin2_toNat]

theorem bits_packState_getA {w : ℕ} (x0 : Bits w) (st : PState w) (q : Fin w) :
    ((bits (packState x0 st))[w + q.val]?.getD false).toNat = (st.a q).val := by
  have h := bits_get (packState x0 st) ⟨w + q.val, by omega⟩
  have h1 : ¬ (w + q.val < w) := by omega
  have h2 : w + q.val < 2 * w := by omega
  simp only [packState, h1, h2, dite_false, dite_true, Nat.add_sub_cancel_left, Fin.eta] at h
  rw [h, decide_fin2_toNat]

theorem bits_packState_getB {w : ℕ} (x0 : Bits w) (st : PState w) (q : Fin w) :
    ((bits (packState x0 st))[2 * w + q.val]?.getD false).toNat = (st.b q).val := by
  have h := bits_get (packState x0 st) ⟨2 * w + q.val, by omega⟩
  have h1 : ¬ (2 * w + q.val < w) := by omega
  have h2 : ¬ (2 * w + q.val < 2 * w) := by omega
  simp only [packState, h1, h2, dite_false, Nat.add_sub_cancel_left, Fin.eta] at h
  rw [h, decide_fin2_toNat]

theorem bits_packState_setA {w : ℕ} (x0 : Bits w) (st : PState w) (q : Fin w) (c : Fin 2) :
    (bits (packState x0 st)).set (w + q.val) (decide (c = 1)) =
      bits (packState x0 ⟨st.s, Function.update st.a q c, st.b⟩) := by
  apply List.ext_getElem (by simp [bits_length])
  intro j hj hk
  rw [List.getElem_set]
  simp only [bits, List.getElem_ofFn, packState]
  by_cases heq : w + q.val = j
  · subst heq
    have h1 : ¬ (w + q.val < w) := by omega
    have h2 : w + q.val < 2 * w := by omega
    simp [h1, h2]
  · rw [ite_eq_right heq]
    by_cases h1 : j < w
    · simp [h1]
    · by_cases h2 : j < 2 * w
      · have hne : (⟨j - w, by omega⟩ : Fin w) ≠ q := by
          intro h; apply heq; have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, h2, hne]
      · simp [h1, h2]

theorem bits_packState_setB {w : ℕ} (x0 : Bits w) (st : PState w) (q : Fin w) (c : Fin 2) :
    (bits (packState x0 st)).set (2 * w + q.val) (decide (c = 1)) =
      bits (packState x0 ⟨st.s, st.a, Function.update st.b q c⟩) := by
  apply List.ext_getElem (by simp [bits_length])
  intro j hj hk
  have hj3 : j < 3 * w := by rw [bits_length] at hk; exact hk
  rw [List.getElem_set]
  simp only [bits, List.getElem_ofFn, packState]
  by_cases heq : 2 * w + q.val = j
  · subst heq
    have h1 : ¬ (2 * w + q.val < w) := by omega
    have h2 : ¬ (2 * w + q.val < 2 * w) := by omega
    simp [h1, h2]
  · rw [ite_eq_right heq]
    by_cases h1 : j < w
    · simp [h1]
    · by_cases h2 : j < 2 * w
      · simp [h1, h2]
      · have hne : (⟨j - 2 * w, by omega⟩ : Fin w) ≠ q := by
          intro h; apply heq; have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, h2, hne]

private def gateTag {w : ℕ} : QGate w → ℕ
  | .H _ => 1
  | .CNOT _ _ => 3
  | _ => 0

private def gateArgs {w : ℕ} : QGate w → Word
  | .H q => field q.val
  | .CNOT c t => field c.val ++ field t.val
  | _ => []

private theorem hc_code_eq {w : ℕ} (g : QGate w) (hg : IsHC g) :
    g.code = field (gateTag g) ++ gateArgs g := by
  rcases hg with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ <;> simp [QGate.code, gateTag, gateArgs, append_assoc]

private theorem hc_isCNOT_of_tag {w : ℕ} (g : QGate w) (hg : IsHC g) (hpos : 0 < gateTag g - 1) :
    ∃ c t : Fin w, g = .CNOT c t := by
  rcases hg with ⟨q, rfl⟩ | ⟨c, t, rfl⟩
  · simp [gateTag] at hpos
  · exact ⟨c, t, rfl⟩

private theorem hc_isH_of_tag {w : ℕ} (g : QGate w) (hg : IsHC g) (hnot : ¬ 0 < gateTag g - 1) :
    ∃ q : Fin w, g = .H q := by
  rcases hg with ⟨q, rfl⟩ | ⟨c, t, rfl⟩
  · exact ⟨q, rfl⟩
  · simp [gateTag] at hnot

private theorem reverse_flatMap_length {α : Type} (l : List α) (f : α → Word) :
    (l.reverse.flatMap f).length = (l.flatMap f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [reverse_cons, List.flatMap_append, flatMap_cons, flatMap_nil,
      append_nil, length_append, ih]
    omega

private theorem revStep_H {J : Type}
    (r1 k n a o : J → ℕ) (q : J → ℕ) (u' x v : J → Word) (hn : ∀ j, n j = (x j).length) :
    PC (fun j => enc [0, r1 j, k j, n j, a j, o j, (field 1 ++ field (q j) ++ u' j).length,
          (v j).length, q j] (u' j ++ x j ++ v j))
       (fun j => enc [r1 j, k j, n j, a j, o j, (u' j).length,
          (field 1 ++ field (q j) ++ v j).length] (u' j ++ x j ++ (field 1 ++ field (q j) ++ v j))) := by
  let gLen (j : J) := q j + 3
  have hgl (j : J) : (field 1 ++ field (q j)).length = gLen j := by
    simp only [length_append, markLen, gLen]; omega
  let uLen (j : J) := (field 1 ++ field (q j) ++ u' j).length
  have huLen (j : J) : uLen j - (q j + 3) = (u' j).length := by
    simp only [uLen, length_append, hgl, gLen]; omega
  have hvLen (j : J) : (v j).length + (q j + 3) = (field 1 ++ field (q j) ++ v j).length := by
    simp only [length_append, hgl, gLen]; omega
  let rA (j : J) := [0, r1 j, k j, n j, a j, o j, uLen j, (v j).length, q j]
  let lB (j : J) := [r1 j, k j, n j, a j, o j, (u' j).length, (field 1 ++ field (q j) ++ v j).length, q j]
  let lC (j : J) := [r1 j, k j, n j, a j, o j, (u' j).length, (field 1 ++ field (q j) ++ v j).length]
  have s1 := Gap.regs 9 rA (fun _ => rfl) (fun j => u' j ++ x j ++ v j)
    [fun e => (Lang.read 6 e - (Lang.read 8 e + 3)) + Lang.read 3 e,
     Lang.read 1, Lang.read 2, Lang.read 3, Lang.read 4, Lang.read 5,
     fun e => Lang.read 6 e - (Lang.read 8 e + 3),
     fun e => Lang.read 7 e + (Lang.read 8 e + 3),
     Lang.read 8] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.add (.sub (.var 6) (.add (.var 8) (.const 3))) (.var 3),
        .var 1, .var 2, .var 3, .var 4, .var 5,
        .sub (.var 6) (.add (.var 8) (.const 3)),
        .add (.var 7) (.add (.var 8) (.const 3)),
        .var 8⟩)
  have hs1 (j : J) :
      [uLen j - (q j + 3) + n j, r1 j, k j, n j, a j, o j,
        uLen j - (q j + 3), (v j).length + (q j + 3), q j] =
      ((u' j ++ x j).length) :: lB j := by
    simp only [lB, List.cons.injEq, and_true, true_and]
    exact ⟨by rw [huLen j, hn j, length_append], huLen j, hvLen j⟩
  have s2 := rotate 8 lB (fun _ => rfl) (fun j => u' j ++ x j) v
  have s3 := Gap.regs 8 lB (fun _ => rfl) (fun j => v j ++ (u' j ++ x j))
    [Lang.read 6, Lang.read 0, Lang.read 1, Lang.read 2, Lang.read 3,
     Lang.read 4, Lang.read 5, Lang.read 6, fun _ => 1, Lang.read 7] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 6, .var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .const 1, .var 7⟩)
  have s4 := rotate 7 lC (fun _ => rfl) (fun j => field 1 ++ field (q j) ++ v j) (fun j => u' j ++ x j)
  have h1 : PC (fun j => enc (rA j) (u' j ++ x j ++ v j))
      (fun j => field (u' j ++ x j).length ++ enc (lB j) ((u' j ++ x j) ++ v j)) := by
    simpa only [rA, map_cons, map_nil, Lang.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hs1, enc, flatMap_cons, append_assoc] using s1
  have h3 : PC (fun j => enc (lB j) (v j ++ (u' j ++ x j)))
      (fun j => field (field 1 ++ field (q j) ++ v j).length ++
        enc (lC j) ((field 1 ++ field (q j) ++ v j) ++ (u' j ++ x j))) := by
    simpa only [lB, lC, map_cons, map_nil, Lang.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, enc, flatMap_cons, flatMap_nil, append_nil, append_assoc] using s3
  simpa only [rA, uLen, lC, append_assoc] using seqC (seqC (seqC h1 s2) h3) s4

private theorem revStep_CNOT {J : Type}
    (r1 k n a o : J → ℕ) (c t : J → ℕ) (u' x v : J → Word) (hn : ∀ j, n j = (x j).length) :
    PC (fun j => enc [2, r1 j, k j, n j, a j, o j,
          (field 3 ++ field (c j) ++ field (t j) ++ u' j).length,
          (v j).length, c j, t j] (u' j ++ x j ++ v j))
       (fun j => enc [r1 j, k j, n j, a j, o j, (u' j).length,
          (field 3 ++ field (c j) ++ field (t j) ++ v j).length]
          (u' j ++ x j ++ (field 3 ++ field (c j) ++ field (t j) ++ v j))) := by
  let gLen (j : J) := c j + t j + 6
  have hgl (j : J) : (field 3 ++ field (c j) ++ field (t j)).length = gLen j := by
    simp only [length_append, markLen, gLen]; omega
  let uLen (j : J) := (field 3 ++ field (c j) ++ field (t j) ++ u' j).length
  have huLen (j : J) : uLen j - (c j + t j + 6) = (u' j).length := by
    simp only [uLen, length_append, hgl, gLen]; omega
  have hvLen (j : J) : (v j).length + (c j + t j + 6) = (field 3 ++ field (c j) ++ field (t j) ++ v j).length := by
    simp only [length_append, hgl, gLen]; omega
  let rA (j : J) := [2, r1 j, k j, n j, a j, o j, uLen j, (v j).length, c j, t j]
  let lB (j : J) := [r1 j, k j, n j, a j, o j, (u' j).length,
    (field 3 ++ field (c j) ++ field (t j) ++ v j).length, c j, t j]
  let lC (j : J) := [r1 j, k j, n j, a j, o j, (u' j).length,
    (field 3 ++ field (c j) ++ field (t j) ++ v j).length]
  have s1 := Gap.regs 10 rA (fun _ => rfl) (fun j => u' j ++ x j ++ v j)
    [fun e => (Lang.read 6 e - (Lang.read 8 e + Lang.read 9 e + 6)) + Lang.read 3 e,
     Lang.read 1, Lang.read 2, Lang.read 3, Lang.read 4, Lang.read 5,
     fun e => Lang.read 6 e - (Lang.read 8 e + Lang.read 9 e + 6),
     fun e => Lang.read 7 e + (Lang.read 8 e + Lang.read 9 e + 6),
     Lang.read 8, Lang.read 9] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.add (.sub (.var 6) (.add (.add (.var 8) (.var 9)) (.const 6))) (.var 3),
        .var 1, .var 2, .var 3, .var 4, .var 5,
        .sub (.var 6) (.add (.add (.var 8) (.var 9)) (.const 6)),
        .add (.var 7) (.add (.add (.var 8) (.var 9)) (.const 6)),
        .var 8, .var 9⟩)
  have hs1 (j : J) :
      [uLen j - (c j + t j + 6) + n j, r1 j, k j, n j, a j, o j,
        uLen j - (c j + t j + 6), (v j).length + (c j + t j + 6), c j, t j] =
      ((u' j ++ x j).length) :: lB j := by
    simp only [lB, List.cons.injEq, and_true, true_and]
    exact ⟨by rw [huLen j, hn j, length_append], huLen j, hvLen j⟩
  have s2 := rotate 9 lB (fun _ => rfl) (fun j => u' j ++ x j) v
  have s3 := Gap.regs 9 lB (fun _ => rfl) (fun j => v j ++ (u' j ++ x j))
    [Lang.read 6, Lang.read 0, Lang.read 1, Lang.read 2, Lang.read 3,
     Lang.read 4, Lang.read 5, Lang.read 6, fun _ => 3, Lang.read 7, Lang.read 8] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 6, .var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6,
        .const 3, .var 7, .var 8⟩)
  have s4 := rotate 7 lC (fun _ => rfl)
    (fun j => field 3 ++ field (c j) ++ field (t j) ++ v j) (fun j => u' j ++ x j)
  have h1 : PC (fun j => enc (rA j) (u' j ++ x j ++ v j))
      (fun j => field (u' j ++ x j).length ++ enc (lB j) ((u' j ++ x j) ++ v j)) := by
    simpa only [rA, map_cons, map_nil, Lang.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hs1, enc, flatMap_cons, append_assoc] using s1
  have h3 : PC (fun j => enc (lB j) (v j ++ (u' j ++ x j)))
      (fun j => field (field 3 ++ field (c j) ++ field (t j) ++ v j).length ++
        enc (lC j) ((field 3 ++ field (c j) ++ field (t j) ++ v j) ++ (u' j ++ x j))) := by
    simpa only [lB, lC, map_cons, map_nil, Lang.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, enc, flatMap_cons, flatMap_nil, append_nil, append_assoc] using s3
  simpa only [rA, uLen, lC, append_assoc] using seqC (seqC (seqC h1 s2) h3) s4

theorem reverseGates (x : ι → Word) (C : ∀ i, Program QGate (x i).length)
    (hHC : ∀ i, ∀ g ∈ (C i).gates, IsHC g) :
    PC (fun i => enc [(x i).length, (C i).ancillas, (C i).output.val, (C i).gates.length]
          ((C i).gates.flatMap QGate.code ++ x i))
       (fun i => enc [(C i).gates.length, (x i).length, (C i).ancillas, (C i).output.val]
          (x i ++ (C i).gates.reverse.flatMap QGate.code)) := by
  let n (i : ι) := (x i).length
  let a (i : ι) := (C i).ancillas
  let o (i : ι) := (C i).output.val
  let k (i : ι) := (C i).gates.length
  let u (i : ι) (j : ℕ) := ((C i).gates.drop j).flatMap QGate.code
  let v (i : ι) (j : ℕ) := (((C i).gates.take j).reverse).flatMap QGate.code
  let body (i : ι) (j : ℕ) :=
    enc [k i, n i, a i, o i, (u i j).length, (v i j).length] (u i j ++ x i ++ v i j)
  have hsum (i : ι) (j : ℕ) : (u i j).length + (v i j).length = ((C i).gates.flatMap QGate.code).length := by
    have hsplit := congrArg (fun l : List (QGate (n i + a i)) => (l.flatMap QGate.code).length)
      (List.take_append_drop j (C i).gates)
    simp only [List.flatMap_append, length_append] at hsplit
    rw [show (v i j).length = (((C i).gates.take j).flatMap QGate.code).length from
      reverse_flatMap_length _ _]
    dsimp only [u]
    omega
  have hsetup :
      PC (fun i => enc [n i, a i, o i, k i] ((C i).gates.flatMap QGate.code ++ x i))
         (fun i => field (k i) ++ body i 0) := by
    let z (i : ι) := enc [n i, a i, o i, k i] ((C i).gates.flatMap QGate.code ++ x i)
    have hregs := Gap.regs 5 (fun i => [(z i).length, n i, a i, o i, k i]) (fun _ => rfl)
      (fun i => (C i).gates.flatMap QGate.code ++ x i)
      [Lang.read 4, Lang.read 4, Lang.read 1, Lang.read 2, Lang.read 3,
       fun e => Lang.read 0 e - spanAt 1 4 e - Lang.read 1 e, fun _ => 0] (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨.var 4, .var 4, .var 1, .var 2, .var 3,
          .sub (.sub (.var 0) (spanAt_num 1 4)) (.var 1), .const 0⟩)
    have hlen (i : ι) :
        (z i).length - spanAt 1 4 [(z i).length, n i, a i, o i, k i] - n i =
        ((C i).gates.flatMap QGate.code).length := by
      have hsp := spanAt_length [(z i).length] [n i, a i, o i, k i]
      simp only [List.length_cons, List.length_nil, singleton_append] at hsp
      rw [hsp]
      simp only [z, enc, length_append, n]
      omega
    have hregs' :
        PC (fun i => field (z i).length ++ z i) (fun i => field (k i) ++ body i 0) := by
      simp only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] at hregs
      simp only [hlen] at hregs
      simpa only [z, body, u, v, List.drop_zero, List.take_zero, List.reverse_nil,
        flatMap_nil, length_nil, append_nil, enc, flatMap_cons, append_assoc] using hregs
    exact seqC (Gap.Head.mark z) hregs'
  have hwidth : ∃ b q : ℕ, ∀ i, ∀ j < k i, (body i j).length ≤ b * (k i + (body i 0).length + 1) ^ q := by
    refine ⟨1, 1, fun i j _ => ?_⟩
    have hs := hsum i j
    simp only [body, enc, flatMap_cons, flatMap_nil, append_nil, length_append,
      markLen, one_mul, pow_one, u, v, List.drop_zero, List.take_zero, List.reverse_nil,
      length_nil] at hs ⊢
    omega
  have hstep :
      PC (fun e : Edge k => field (k e.val.1 - e.val.2) ++ body e.val.1 e.val.2)
         (fun e => field (k e.val.1 - e.val.2) ++ body e.val.1 (e.val.2 + 1)) := by
    let g (e : Edge k) := (C e.val.1).gates[e.val.2]'e.property
    have hgHC (e : Edge k) : IsHC (g e) := hHC e.val.1 (g e) (List.getElem_mem e.property)
    let u' (e : Edge k) := u e.val.1 (e.val.2 + 1)
    let v0 (e : Edge k) := v e.val.1 e.val.2
    have hu_split (e : Edge k) : u e.val.1 e.val.2 = (g e).code ++ u' e := by
      simp only [u, u', g]
      rw [List.drop_eq_getElem_cons e.property, flatMap_cons]
    have hv_split (e : Edge k) : v e.val.1 (e.val.2 + 1) = (g e).code ++ v0 e := by
      simp only [v, v0, g]
      rw [List.take_succ_eq_append_getElem e.property, List.reverse_append,
        List.reverse_singleton, singleton_append, flatMap_cons]
    have hdisp := Gap.regs 8
      (fun e : Edge k => [k e.val.1 - e.val.2, k e.val.1, n e.val.1, a e.val.1, o e.val.1,
        (u e.val.1 e.val.2).length, (v0 e).length, gateTag (g e)])
      (fun _ => rfl)
      (fun e => gateArgs (g e) ++ u' e ++ x e.val.1 ++ v0 e)
      [fun env => Lang.read 7 env - 1, Lang.read 0, Lang.read 1, Lang.read 2,
       Lang.read 3, Lang.read 4, Lang.read 5, Lang.read 6] (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨.sub (.var 7) (.const 1), .var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6⟩)
    let mid (e : Edge k) :=
      enc [gateTag (g e) - 1, k e.val.1 - e.val.2, k e.val.1, n e.val.1, a e.val.1, o e.val.1,
        (u e.val.1 e.val.2).length, (v0 e).length]
        (gateArgs (g e) ++ u' e ++ x e.val.1 ++ v0 e)
    have hdisp' : PC (fun e : Edge k => field (k e.val.1 - e.val.2) ++ body e.val.1 e.val.2) mid := by
      have hsrc (e : Edge k) :
          field (k e.val.1 - e.val.2) ++ body e.val.1 e.val.2 =
          enc [k e.val.1 - e.val.2, k e.val.1, n e.val.1, a e.val.1, o e.val.1,
            (u e.val.1 e.val.2).length, (v0 e).length, gateTag (g e)]
            (gateArgs (g e) ++ u' e ++ x e.val.1 ++ v0 e) := by
        have hpay : u e.val.1 e.val.2 ++ x e.val.1 ++ v0 e =
            field (gateTag (g e)) ++ (gateArgs (g e) ++ u' e ++ x e.val.1 ++ v0 e) := by
          rw [hu_split e, hc_code_eq (g e) (hgHC e)]
          simp only [append_assoc]
        dsimp only [body, v0]
        rw [hpay]
        simp only [v0, enc, flatMap_cons, flatMap_nil, append_nil, append_assoc]
      have hdst (e : Edge k) :
          enc (List.map (fun f => f [k e.val.1 - e.val.2, k e.val.1, n e.val.1, a e.val.1, o e.val.1,
              (u e.val.1 e.val.2).length, (v0 e).length, gateTag (g e)])
            [fun env => Lang.read 7 env - 1, Lang.read 0, Lang.read 1, Lang.read 2,
             Lang.read 3, Lang.read 4, Lang.read 5, Lang.read 6])
            (gateArgs (g e) ++ u' e ++ x e.val.1 ++ v0 e) = mid e := rfl
      simpa only [hsrc, hdst] using hdisp
    refine seqC hdisp' (CondTM.by_head mid _ ?_ ?_)
    · let J := {e : Edge k // (mid e).head? = some true}
      have hCNOT (e : J) : ∃ c t : Fin (n e.val.val.1 + a e.val.val.1), g e.val = .CNOT c t := by
        apply hc_isCNOT_of_tag (g e.val) (hgHC e.val)
        have hh := e.property
        simp only [mid, enc, flatMap_cons, append_assoc] at hh
        exact (fieldHead _ _).mp hh
      let c (e : J) := (Classical.choose (hCNOT e)).val
      let t (e : J) := (Classical.choose (Classical.choose_spec (hCNOT e))).val
      have hg_eq (e : J) : g e.val = .CNOT (Classical.choose (hCNOT e))
          (Classical.choose (Classical.choose_spec (hCNOT e))) :=
        Classical.choose_spec (Classical.choose_spec (hCNOT e))
      have hrun := revStep_CNOT
        (fun e : J => k e.val.val.1 - e.val.val.2)
        (fun e => k e.val.val.1) (fun e => n e.val.val.1)
        (fun e => a e.val.val.1) (fun e => o e.val.val.1)
        c t (fun e => u' e.val) (fun e => x e.val.val.1) (fun e => v0 e.val) (fun _ => rfl)
      have hsrc (e : J) : mid e.val =
          enc [2, k e.val.val.1 - e.val.val.2, k e.val.val.1, n e.val.val.1, a e.val.val.1, o e.val.val.1,
            (field 3 ++ field (c e) ++ field (t e) ++ u' e.val).length,
            (v0 e.val).length, c e, t e] (u' e.val ++ x e.val.val.1 ++ v0 e.val) := by
        dsimp only [mid]
        rw [hu_split e.val, hg_eq e]
        simp only [QGate.code, gateTag, gateArgs, c, t,
          enc, flatMap_cons, flatMap_nil, append_nil, append_assoc]
      have hdst (e : J) :
          field (k e.val.val.1 - e.val.val.2) ++ body e.val.val.1 (e.val.val.2 + 1) =
          enc [k e.val.val.1 - e.val.val.2, k e.val.val.1, n e.val.val.1, a e.val.val.1, o e.val.val.1,
            (u' e.val).length, (field 3 ++ field (c e) ++ field (t e) ++ v0 e.val).length]
            (u' e.val ++ x e.val.val.1 ++ (field 3 ++ field (c e) ++ field (t e) ++ v0 e.val)) := by
        dsimp only [body]
        rw [hv_split e.val, hg_eq e]
        simp only [QGate.code, u', c, t,
          enc, flatMap_cons, flatMap_nil, append_nil, append_assoc]
      simpa only [hsrc, hdst] using hrun
    · let J := {e : Edge k // (mid e).head? ≠ some true}
      have hH (e : J) : ∃ q : Fin (n e.val.val.1 + a e.val.val.1), g e.val = .H q := by
        apply hc_isH_of_tag (g e.val) (hgHC e.val)
        intro hpos
        apply e.property
        simp only [mid, enc, flatMap_cons, append_assoc]
        exact (fieldHead _ _).mpr hpos
      let q (e : J) := (Classical.choose (hH e)).val
      have hg_eq (e : J) : g e.val = .H (Classical.choose (hH e)) := Classical.choose_spec (hH e)
      have hrun := revStep_H
        (fun e : J => k e.val.val.1 - e.val.val.2)
        (fun e => k e.val.val.1) (fun e => n e.val.val.1)
        (fun e => a e.val.val.1) (fun e => o e.val.val.1)
        q (fun e => u' e.val) (fun e => x e.val.val.1) (fun e => v0 e.val) (fun _ => rfl)
      have hsrc (e : J) : mid e.val =
          enc [0, k e.val.val.1 - e.val.val.2, k e.val.val.1, n e.val.val.1, a e.val.val.1, o e.val.val.1,
            (field 1 ++ field (q e) ++ u' e.val).length,
            (v0 e.val).length, q e] (u' e.val ++ x e.val.val.1 ++ v0 e.val) := by
        dsimp only [mid]
        rw [hu_split e.val, hg_eq e]
        simp only [QGate.code, gateTag, gateArgs, q,
          enc, flatMap_cons, flatMap_nil, append_nil, append_assoc]
      have hdst (e : J) :
          field (k e.val.val.1 - e.val.val.2) ++ body e.val.val.1 (e.val.val.2 + 1) =
          enc [k e.val.val.1 - e.val.val.2, k e.val.val.1, n e.val.val.1, a e.val.val.1, o e.val.val.1,
            (u' e.val).length, (field 1 ++ field (q e) ++ v0 e.val).length]
            (u' e.val ++ x e.val.val.1 ++ (field 1 ++ field (q e) ++ v0 e.val)) := by
        dsimp only [body]
        rw [hv_split e.val, hg_eq e]
        simp only [QGate.code, u', q,
          enc, flatMap_cons, flatMap_nil, append_nil, append_assoc]
      simpa only [hsrc, hdst] using hrun
  have hloop := countDn k body hwidth hstep
  have hclean := Gap.regs 6
    (fun i => [k i, n i, a i, o i, 0, ((C i).gates.reverse.flatMap QGate.code).length])
    (fun _ => rfl)
    (fun i => x i ++ (C i).gates.reverse.flatMap QGate.code)
    [Lang.read 0, Lang.read 1, Lang.read 2, Lang.read 3] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 0, .var 1, .var 2, .var 3⟩)
  have hloop' :
      PC (fun i => field (k i) ++ body i 0)
         (fun i => enc [k i, n i, a i, o i, 0, ((C i).gates.reverse.flatMap QGate.code).length]
           (x i ++ (C i).gates.reverse.flatMap QGate.code)) := by
    simpa only [body, u, v, k, List.drop_length, List.take_length, flatMap_nil, length_nil,
      nil_append] using hloop
  exact seqC hsetup (seqC hloop' (by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] using hclean))

def simTape (w : ℕ) (x0 : Bits w) (rem : List (QGate w)) (st : PState w) : Word :=
  enc [rem.length, w, st.s.val] (rem.flatMap QGate.code ++ bits (packState x0 st))

theorem setupSim (x : ι → Word) (C : ∀ i, Program QGate (x i).length) :
    PC (fun i => enc [(C i).gates.length, (x i).length, (C i).ancillas, (C i).output.val]
          (x i ++ (C i).gates.reverse.flatMap QGate.code))
       (fun i => simTape ((x i).length + (C i).ancillas) (initial (x i) (C i).ancillas)
          (C i).gates.reverse (initState (C i).output)) := by
  let k (i : ι) := (C i).gates.length
  let n (i : ι) := (x i).length
  let a (i : ι) := (C i).ancillas
  let o (i : ι) := (C i).output.val
  let w (i : ι) := n i + a i
  let revC (i : ι) := (C i).gates.reverse.flatMap QGate.code
  have s1 := Gap.regs 4 (fun i => [k i, n i, a i, o i]) (fun _ => rfl)
    (fun i => x i ++ revC i)
    [Lang.read 1, fun e => Lang.read 2 e + 2 * (Lang.read 1 e + Lang.read 2 e),
     Lang.read 0, fun e => Lang.read 1 e + Lang.read 2 e, Lang.read 3] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 1, .add (.var 2) (.mul (.const 2) (.add (.var 1) (.var 2))),
        .var 0, .add (.var 1) (.var 2), .var 3⟩)
  have s2 := rotate 4 (fun i => [a i + 2 * w i, k i, w i, o i]) (fun _ => rfl) x revC
  have s3 := zeros (fun i => a i + 2 * w i)
    (fun i => enc [k i, w i, o i] (revC i ++ x i))
  have s4 := Gap.regs 3 (fun i => [k i, w i, o i]) (fun _ => rfl)
    (fun i => revC i ++ bits (packState (initial (x i) (a i)) ⟨0, 0, 0⟩))
    [fun e => Lang.read 1 e - Lang.read 2 e, Lang.read 0, Lang.read 1, fun _ => 0] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.sub (.var 1) (.var 2), .var 0, .var 1, .const 0⟩)
  have s5 := store 3 (fun i => [k i, w i, 0]) (fun _ => rfl)
    (fun i => 3 * w i)
    (fun i => packState (initial (x i) (a i)) ⟨0, 0, 0⟩)
    (fun i => ⟨2 * w i + o i, by have := (C i).output.isLt; unfold w n a o; omega⟩)
    revC true
  have hdist (i : ι) : 3 * w i - (2 * w i + o i) = w i - o i := by omega
  have hset (i : ι) :
      (bits (packState (initial (x i) (a i)) ⟨0, 0, 0⟩)).set (2 * w i + o i) true =
      bits (packState (initial (x i) (a i)) (initState (C i).output)) := by
    have h := bits_packState_setB (initial (x i) (a i)) ⟨0, 0, 0⟩ (C i).output 1
    have hupd : Function.update (0 : Bits (w i)) (C i).output 1 = (initState (C i).output).b := by
      funext j
      by_cases hj : j = (C i).output <;> simp [hj, initState]
    rw [hupd] at h
    exact h
  have h1 : PC (fun i => enc [k i, n i, a i, o i] (x i ++ revC i))
      (fun i => field (x i).length ++ enc [a i + 2 * w i, k i, w i, o i] (x i ++ revC i)) := by
    simpa only [n, w, map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using s1
  have h3 : PC (fun i => enc [a i + 2 * w i, k i, w i, o i] (revC i ++ x i))
      (fun i => enc [k i, w i, o i] (revC i ++ bits (packState (initial (x i) (a i)) ⟨0, 0, 0⟩))) := by
    simpa only [enc, flatMap_cons, append_assoc, bits_packState_init, n, a, w] using s3
  have h4 : PC (fun i => enc [k i, w i, o i] (revC i ++ bits (packState (initial (x i) (a i)) ⟨0, 0, 0⟩)))
      (fun i => field (w i - o i) ++ enc [k i, w i, 0]
        (revC i ++ bits (packState (initial (x i) (a i)) ⟨0, 0, 0⟩))) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using s4
  have h5 : PC (fun i => field (w i - o i) ++ enc [k i, w i, 0]
        (revC i ++ bits (packState (initial (x i) (a i)) ⟨0, 0, 0⟩)))
      (fun i => simTape (w i) (initial (x i) (a i)) (C i).gates.reverse (initState (C i).output)) := by
    simpa only [hdist, hset, simTape, revC, k, List.length_reverse, initState, Fin.val_zero] using s5
  exact seqC (seqC (seqC (seqC h1 s2) h3) h4) h5

private theorem simStep_H {J : Type} (w : J → ℕ) (x0 : ∀ j, Bits (w j))
    (rem : ∀ j, List (QGate (w j))) (st : ∀ j, PState (w j)) (q : ∀ j, Fin (w j)) :
    PC (fun j => enc [0, (rem j).length + 1, w j, (st j).s.val, (q j).val]
          ((rem j).flatMap QGate.code ++ bits (packState (x0 j) (st j))))
       (fun j => simTape (w j) (x0 j) (rem j) (stepGate (.H (q j)) (st j))) := by
  let u (j : J) := (rem j).flatMap QGate.code
  let k (j : J) := (rem j).length
  let s (j : J) := (st j).s
  let aq (j : J) := (st j).a (q j)
  let bq (j : J) := (st j).b (q j)
  let da (j : J) := 2 * w j - (q j).val
  let db (j : J) := w j - (q j).val
  let p0 (j : J) := packState (x0 j) (st j)
  let st1 (j : J) : PState (w j) := ⟨s j + aq j * bq j, Function.update (st j).a (q j) (bq j), (st j).b⟩
  let st2 (j : J) : PState (w j) := stepGate (.H (q j)) (st j)
  let v0 (j : J) := u j ++ bits (p0 j)
  have hda (j : J) : 3 * w j - (w j + (q j).val) = da j := by have := (q j).isLt; unfold da; omega
  have hdb (j : J) : 3 * w j - (2 * w j + (q j).val) = db j := by have := (q j).isLt; unfold db; omega
  have r1 := Gap.regs 5 (fun j => [0, k j + 1, w j, (s j).val, (q j).val]) (fun _ => rfl) v0
    [fun e => 2 * Lang.read 2 e - Lang.read 4 e,
     fun e => Lang.read 2 e - Lang.read 4 e,
     fun e => 2 * Lang.read 2 e - Lang.read 4 e,
     fun e => Lang.read 1 e - 1, Lang.read 2, Lang.read 3] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.sub (.mul (.const 2) (.var 2)) (.var 4),
        .sub (.var 2) (.var 4),
        .sub (.mul (.const 2) (.var 2)) (.var 4),
        .sub (.var 1) (.const 1), .var 2, .var 3⟩)
  have f1 := fetch 5 (fun j => [db j, da j, k j, w j, (s j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p0 (fun j => ⟨w j + (q j).val, by have := (q j).isLt; omega⟩) u
  have r2 := Gap.regs 6 (fun j => [(aq j).val, db j, da j, k j, w j, (s j).val]) (fun _ => rfl) v0
    [Lang.read 1, Lang.read 0, Lang.read 2, Lang.read 1, Lang.read 3, Lang.read 4, Lang.read 5] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 1, .var 0, .var 2, .var 1, .var 3, .var 4, .var 5⟩)
  have f2 := fetch 6 (fun j => [(aq j).val, da j, db j, k j, w j, (s j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p0 (fun j => ⟨2 * w j + (q j).val, by have := (q j).isLt; omega⟩) u
  have r3 := Gap.regs 7 (fun j => [(bq j).val, (aq j).val, da j, db j, k j, w j, (s j).val])
    (fun _ => rfl) v0
    [Lang.read 0, Lang.read 2, Lang.read 1, Lang.read 3, Lang.read 4, Lang.read 5,
     fun e => Lang.read 6 e + Lang.read 1 e * Lang.read 0 e -
       2 * (Lang.read 6 e * (Lang.read 1 e * Lang.read 0 e))] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 0, .var 2, .var 1, .var 3, .var 4, .var 5,
        .sub (.add (.var 6) (.mul (.var 1) (.var 0)))
          (.mul (.const 2) (.mul (.var 6) (.mul (.var 1) (.var 0))))⟩)
  have pA := put 5 (fun j => [(aq j).val, db j, k j, w j, (s j + aq j * bq j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p0 (fun j => ⟨w j + (q j).val, by have := (q j).isLt; omega⟩) u
    (fun j => decide (bq j = 1))
  have pB := put 3 (fun j => [k j, w j, (s j + aq j * bq j).val]) (fun _ => rfl)
    (fun j => 3 * w j) (fun j => packState (x0 j) (st1 j))
    (fun j => ⟨2 * w j + (q j).val, by have := (q j).isLt; omega⟩) u
    (fun j => decide (aq j = 1))
  have h1 : PC (fun j => enc [0, k j + 1, w j, (s j).val, (q j).val] (v0 j))
      (fun j => field (da j) ++ enc [db j, da j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [da, db, map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.add_sub_cancel,
      enc, flatMap_cons, append_assoc] using r1
  have hf1 : PC (fun j => field (da j) ++ enc [db j, da j, k j, w j, (s j).val] (v0 j))
      (fun j => enc [(aq j).val, db j, da j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [hda, bits_packState_getA, aq, p0, v0, enc, flatMap_cons, append_assoc] using f1
  have h2 : PC (fun j => enc [(aq j).val, db j, da j, k j, w j, (s j).val] (v0 j))
      (fun j => field (db j) ++ enc [(aq j).val, da j, db j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using r2
  have hf2 : PC (fun j => field (db j) ++ enc [(aq j).val, da j, db j, k j, w j, (s j).val] (v0 j))
      (fun j => enc [(bq j).val, (aq j).val, da j, db j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [hdb, bits_packState_getB, bq, p0, v0, enc, flatMap_cons, append_assoc] using f2
  have h3 : PC (fun j => enc [(bq j).val, (aq j).val, da j, db j, k j, w j, (s j).val] (v0 j))
      (fun j => field (bq j).val ++ (field (da j) ++
        enc [(aq j).val, db j, k j, w j, (s j + aq j * bq j).val] (v0 j))) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, xor_and_nat,
      enc, flatMap_cons, append_assoc] using r3
  have hpA : PC (fun j => field (bq j).val ++ (field (da j) ++
        enc [(aq j).val, db j, k j, w j, (s j + aq j * bq j).val] (v0 j)))
      (fun j => field (aq j).val ++ (field (db j) ++
        enc [k j, w j, (s j + aq j * bq j).val] (u j ++ bits (packState (x0 j) (st1 j))))) := by
    have hpack (j : J) :
        bits (packState (x0 j) ⟨(st j).s, Function.update (st j).a (q j) (bq j), (st j).b⟩) =
        bits (packState (x0 j) (st1 j)) := rfl
    simpa only [decide_fin2_toNat, hda, bits_packState_setA, hpack, p0, v0,
      enc, flatMap_cons, append_assoc] using pA
  have hpB : PC (fun j => field (aq j).val ++ (field (db j) ++
        enc [k j, w j, (s j + aq j * bq j).val] (u j ++ bits (packState (x0 j) (st1 j)))))
      (fun j => simTape (w j) (x0 j) (rem j) (st2 j)) := by
    simpa only [decide_fin2_toNat, hdb, bits_packState_setB, simTape, st1, st2, stepGate,
      s, aq, bq, k, u, enc, flatMap_cons, append_assoc] using pB
  exact seqC (seqC (seqC (seqC (seqC (seqC h1 hf1) h2) hf2) h3) hpA) hpB

private theorem simStep_CNOT {J : Type} (w : J → ℕ) (x0 : ∀ j, Bits (w j))
    (rem : ∀ j, List (QGate (w j))) (st : ∀ j, PState (w j)) (c t : ∀ j, Fin (w j)) :
    PC (fun j => enc [2, (rem j).length + 1, w j, (st j).s.val, (c j).val, (t j).val]
          ((rem j).flatMap QGate.code ++ bits (packState (x0 j) (st j))))
       (fun j => simTape (w j) (x0 j) (rem j) (stepGate (.CNOT (c j) (t j)) (st j))) := by
  let u (j : J) := (rem j).flatMap QGate.code
  let k (j : J) := (rem j).length
  let s (j : J) := (st j).s
  let ac (j : J) := (st j).a (c j)
  let atv (j : J) := (st j).a (t j)
  let bc (j : J) := (st j).b (c j)
  let bt (j : J) := (st j).b (t j)
  let dac (j : J) := 2 * w j - (c j).val
  let dat (j : J) := 2 * w j - (t j).val
  let dbc (j : J) := w j - (c j).val
  let dbt (j : J) := w j - (t j).val
  let neq (j : J) := 1 - (1 - ((c j).val - (t j).val)) * (1 - ((t j).val - (c j).val))
  let at' (j : J) : Fin 2 := if c j = t j then atv j else atv j + ac j
  let bc' (j : J) : Fin 2 := if c j = t j then bc j else bc j + bt j
  let p0 (j : J) := packState (x0 j) (st j)
  let st1 (j : J) : PState (w j) := ⟨s j, Function.update (st j).a (t j) (at' j), (st j).b⟩
  let p1 (j : J) := packState (x0 j) (st1 j)
  let v0 (j : J) := u j ++ bits (p0 j)
  let v1 (j : J) := u j ++ bits (p1 j)
  have hdac (j : J) : 3 * w j - (w j + (c j).val) = dac j := by have := (c j).isLt; unfold dac; omega
  have hdat (j : J) : 3 * w j - (w j + (t j).val) = dat j := by have := (t j).isLt; unfold dat; omega
  have hdbc (j : J) : 3 * w j - (2 * w j + (c j).val) = dbc j := by have := (c j).isLt; unfold dbc; omega
  have hdbt (j : J) : 3 * w j - (2 * w j + (t j).val) = dbt j := by have := (t j).isLt; unfold dbt; omega
  have hst2 (j : J) :
      (⟨s j, Function.update (st j).a (t j) (at' j), Function.update (st j).b (c j) (bc' j)⟩ : PState (w j)) =
      stepGate (.CNOT (c j) (t j)) (st j) := by
    by_cases hct : c j = t j
    · simp only [stepGate, hct, ite_true, at', bc', atv, bc, Function.update_eq_self, s]
    · simp only [stepGate, hct, ite_false, at', bc', atv, ac, bc, bt, s]
  have r1 := Gap.regs 6 (fun j => [2, k j + 1, w j, (s j).val, (c j).val, (t j).val])
    (fun _ => rfl) v0
    [fun e => 2 * Lang.read 2 e - Lang.read 4 e,
     fun e => 2 * Lang.read 2 e - Lang.read 5 e,
     fun e => Lang.read 2 e - Lang.read 4 e,
     fun e => Lang.read 2 e - Lang.read 5 e,
     fun e => 1 - (1 - (Lang.read 4 e - Lang.read 5 e)) * (1 - (Lang.read 5 e - Lang.read 4 e)),
     fun e => Lang.read 1 e - 1, Lang.read 2, Lang.read 3] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.sub (.mul (.const 2) (.var 2)) (.var 4),
        .sub (.mul (.const 2) (.var 2)) (.var 5),
        .sub (.var 2) (.var 4),
        .sub (.var 2) (.var 5),
        .sub (.const 1) (.mul (.sub (.const 1) (.sub (.var 4) (.var 5)))
          (.sub (.const 1) (.sub (.var 5) (.var 4)))),
        .sub (.var 1) (.const 1), .var 2, .var 3⟩)
  have f1 := fetch 7 (fun j => [dat j, dbc j, dbt j, neq j, k j, w j, (s j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p0 (fun j => ⟨w j + (c j).val, by have := (c j).isLt; omega⟩) u
  have r2 := Gap.regs 8 (fun j => [(ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val])
    (fun _ => rfl) v0
    [Lang.read 1, Lang.read 0, Lang.read 1, Lang.read 2, Lang.read 3,
     Lang.read 4, Lang.read 5, Lang.read 6, Lang.read 7] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 1, .var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7⟩)
  have f2 := fetch 8 (fun j => [(ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val])
    (fun _ => rfl) (fun j => 3 * w j) p0
    (fun j => ⟨w j + (t j).val, by have := (t j).isLt; omega⟩) u
  have r3 := Gap.regs 9
    (fun j => [(atv j).val, (ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val])
    (fun _ => rfl) v0
    [fun e => Lang.read 0 e + Lang.read 5 e * Lang.read 1 e -
       2 * (Lang.read 0 e * (Lang.read 5 e * Lang.read 1 e)),
     Lang.read 2, Lang.read 3, Lang.read 4, Lang.read 5, Lang.read 6, Lang.read 7, Lang.read 8] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.sub (.add (.var 0) (.mul (.var 5) (.var 1)))
          (.mul (.const 2) (.mul (.var 0) (.mul (.var 5) (.var 1)))),
        .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8⟩)
  have pA := put 6 (fun j => [dbc j, dbt j, neq j, k j, w j, (s j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p0 (fun j => ⟨w j + (t j).val, by have := (t j).isLt; omega⟩) u
    (fun j => decide (at' j = 1))
  have r4 := Gap.regs 6 (fun j => [dbc j, dbt j, neq j, k j, w j, (s j).val]) (fun _ => rfl) v1
    [Lang.read 0, Lang.read 1, Lang.read 0, Lang.read 2, Lang.read 3, Lang.read 4, Lang.read 5] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 0, .var 1, .var 0, .var 2, .var 3, .var 4, .var 5⟩)
  have f3 := fetch 6 (fun j => [dbt j, dbc j, neq j, k j, w j, (s j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p1 (fun j => ⟨2 * w j + (c j).val, by have := (c j).isLt; omega⟩) u
  have r5 := Gap.regs 7 (fun j => [(bc j).val, dbt j, dbc j, neq j, k j, w j, (s j).val])
    (fun _ => rfl) v1
    [Lang.read 1, Lang.read 0, Lang.read 2, Lang.read 3, Lang.read 4, Lang.read 5, Lang.read 6] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 6⟩)
  have f4 := fetch 6 (fun j => [(bc j).val, dbc j, neq j, k j, w j, (s j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p1 (fun j => ⟨2 * w j + (t j).val, by have := (t j).isLt; omega⟩) u
  have r6 := Gap.regs 7 (fun j => [(bt j).val, (bc j).val, dbc j, neq j, k j, w j, (s j).val])
    (fun _ => rfl) v1
    [fun e => Lang.read 1 e + Lang.read 3 e * Lang.read 0 e -
       2 * (Lang.read 1 e * (Lang.read 3 e * Lang.read 0 e)),
     Lang.read 2, Lang.read 4, Lang.read 5, Lang.read 6] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.sub (.add (.var 1) (.mul (.var 3) (.var 0)))
          (.mul (.const 2) (.mul (.var 1) (.mul (.var 3) (.var 0)))),
        .var 2, .var 4, .var 5, .var 6⟩)
  have pB := put 3 (fun j => [k j, w j, (s j).val]) (fun _ => rfl)
    (fun j => 3 * w j) p1 (fun j => ⟨2 * w j + (c j).val, by have := (c j).isLt; omega⟩) u
    (fun j => decide (bc' j = 1))
  have h1 : PC (fun j => enc [2, k j + 1, w j, (s j).val, (c j).val, (t j).val] (v0 j))
      (fun j => field (dac j) ++ enc [dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [dac, dat, dbc, dbt, neq, map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.add_sub_cancel,
      enc, flatMap_cons, append_assoc] using r1
  have hf1 : PC (fun j => field (dac j) ++ enc [dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j))
      (fun j => enc [(ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [hdac, bits_packState_getA, ac, p0, v0, enc, flatMap_cons, append_assoc] using f1
  have h2 : PC (fun j => enc [(ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j))
      (fun j => field (dat j) ++
        enc [(ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using r2
  have hf2 : PC (fun j => field (dat j) ++
        enc [(ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j))
      (fun j => enc [(atv j).val, (ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j)) := by
    simpa only [hdat, bits_packState_getA, atv, p0, v0, enc, flatMap_cons, append_assoc] using f2
  have h3 : PC (fun j => enc [(atv j).val, (ac j).val, dat j, dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j))
      (fun j => field (at' j).val ++ (field (dat j) ++
        enc [dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j))) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, cond_xor_nat, at', neq,
      enc, flatMap_cons, append_assoc] using r3
  have hpA : PC (fun j => field (at' j).val ++ (field (dat j) ++
        enc [dbc j, dbt j, neq j, k j, w j, (s j).val] (v0 j)))
      (fun j => enc [dbc j, dbt j, neq j, k j, w j, (s j).val] (v1 j)) := by
    simpa only [decide_fin2_toNat, hdat, bits_packState_setA, p0, p1, st1, v0, v1,
      enc, flatMap_cons, append_assoc] using pA
  have h4 : PC (fun j => enc [dbc j, dbt j, neq j, k j, w j, (s j).val] (v1 j))
      (fun j => field (dbc j) ++ enc [dbt j, dbc j, neq j, k j, w j, (s j).val] (v1 j)) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using r4
  have hf3 : PC (fun j => field (dbc j) ++ enc [dbt j, dbc j, neq j, k j, w j, (s j).val] (v1 j))
      (fun j => enc [(bc j).val, dbt j, dbc j, neq j, k j, w j, (s j).val] (v1 j)) := by
    simpa only [hdbc, bits_packState_getB, bc, p1, st1, v1, enc, flatMap_cons, append_assoc] using f3
  have h5 : PC (fun j => enc [(bc j).val, dbt j, dbc j, neq j, k j, w j, (s j).val] (v1 j))
      (fun j => field (dbt j) ++ enc [(bc j).val, dbc j, neq j, k j, w j, (s j).val] (v1 j)) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using r5
  have hf4 : PC (fun j => field (dbt j) ++ enc [(bc j).val, dbc j, neq j, k j, w j, (s j).val] (v1 j))
      (fun j => enc [(bt j).val, (bc j).val, dbc j, neq j, k j, w j, (s j).val] (v1 j)) := by
    simpa only [hdbt, bits_packState_getB, bt, p1, st1, v1, enc, flatMap_cons, append_assoc] using f4
  have h6 : PC (fun j => enc [(bt j).val, (bc j).val, dbc j, neq j, k j, w j, (s j).val] (v1 j))
      (fun j => field (bc' j).val ++ (field (dbc j) ++ enc [k j, w j, (s j).val] (v1 j))) := by
    simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, cond_xor_nat, bc', neq,
      enc, flatMap_cons, append_assoc] using r6
  have hpB : PC (fun j => field (bc' j).val ++ (field (dbc j) ++ enc [k j, w j, (s j).val] (v1 j)))
      (fun j => simTape (w j) (x0 j) (rem j) (stepGate (.CNOT (c j) (t j)) (st j))) := by
    have hfin (j : J) :
        (bits (p1 j)).set (2 * w j + (c j).val) (decide (bc' j = 1)) =
        bits (packState (x0 j) (stepGate (.CNOT (c j) (t j)) (st j))) := by
      rw [bits_packState_setB]
      dsimp only [st1]
      rw [hst2 j]
    have hsEq (j : J) : (s j).val = (stepGate (.CNOT (c j) (t j)) (st j)).s.val := by
      rw [← hst2 j]
    simpa only [decide_fin2_toNat, hdbc, hfin, hsEq, simTape, k, u, v1,
      enc, flatMap_cons, append_assoc] using pB
  exact seqC (seqC (seqC (seqC (seqC (seqC (seqC (seqC (seqC (seqC (seqC h1 hf1) h2) hf2) h3)
    hpA) h4) hf3) h5) hf4) h6) hpB

theorem simStep {J : Type} (w : J → ℕ) (x0 : ∀ j, Bits (w j))
    (g : ∀ j, QGate (w j)) (hg : ∀ j, IsHC (g j))
    (rem : ∀ j, List (QGate (w j))) (st : ∀ j, PState (w j)) :
    PC (fun j => simTape (w j) (x0 j) (g j :: rem j) (st j))
       (fun j => simTape (w j) (x0 j) (rem j) (stepGate (g j) (st j))) := by
  let payload (j : J) := (rem j).flatMap QGate.code ++ bits (packState (x0 j) (st j))
  have hdisp := Gap.regs 4
    (fun j => [(rem j).length + 1, w j, (st j).s.val, gateTag (g j)])
    (fun _ => rfl)
    (fun j => gateArgs (g j) ++ payload j)
    [fun e => Lang.read 3 e - 1, Lang.read 0, Lang.read 1, Lang.read 2] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.sub (.var 3) (.const 1), .var 0, .var 1, .var 2⟩)
  let mid (j : J) :=
    enc [gateTag (g j) - 1, (rem j).length + 1, w j, (st j).s.val]
      (gateArgs (g j) ++ payload j)
  have hdisp' : PC (fun j => simTape (w j) (x0 j) (g j :: rem j) (st j)) mid := by
    simpa only [simTape, mid, payload, length_cons, flatMap_cons, flatMap_nil, append_nil,
      hc_code_eq (g _) (hg _), enc, append_assoc, map_cons, map_nil, Lang.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] using hdisp
  refine seqC hdisp' (CondTM.by_head mid _ ?_ ?_)
  · let K := {j : J // (mid j).head? = some true}
    have hCNOT (e : K) : ∃ c t : Fin (w e.val), g e.val = .CNOT c t := by
      apply hc_isCNOT_of_tag (g e.val) (hg e.val)
      have hh := e.property
      simp only [mid, enc, flatMap_cons, append_assoc] at hh
      exact (fieldHead _ _).mp hh
    let c (e : K) := Classical.choose (hCNOT e)
    let t (e : K) := Classical.choose (Classical.choose_spec (hCNOT e))
    have hg_eq (e : K) : g e.val = .CNOT (c e) (t e) :=
      Classical.choose_spec (Classical.choose_spec (hCNOT e))
    have hrun := simStep_CNOT (fun e : K => w e.val) (fun e => x0 e.val)
      (fun e => rem e.val) (fun e => st e.val) c t
    have hsrc (e : K) : mid e.val =
        enc [2, (rem e.val).length + 1, w e.val, (st e.val).s.val, (c e).val, (t e).val]
          ((rem e.val).flatMap QGate.code ++ bits (packState (x0 e.val) (st e.val))) := by
      simp only [mid, payload, hg_eq, gateTag, gateArgs, enc, flatMap_cons, flatMap_nil,
        append_nil, append_assoc]
    have hdst (e : K) :
        simTape (w e.val) (x0 e.val) (rem e.val) (stepGate (g e.val) (st e.val)) =
        simTape (w e.val) (x0 e.val) (rem e.val) (stepGate (.CNOT (c e) (t e)) (st e.val)) := by
      rw [hg_eq]
    simpa only [hsrc, hdst] using hrun
  · let K := {j : J // (mid j).head? ≠ some true}
    have hH (e : K) : ∃ q : Fin (w e.val), g e.val = .H q := by
      apply hc_isH_of_tag (g e.val) (hg e.val)
      intro hpos
      apply e.property
      simp only [mid, enc, flatMap_cons, append_assoc]
      exact (fieldHead _ _).mpr hpos
    let q (e : K) := Classical.choose (hH e)
    have hg_eq (e : K) : g e.val = .H (q e) := Classical.choose_spec (hH e)
    have hrun := simStep_H (fun e : K => w e.val) (fun e => x0 e.val)
      (fun e => rem e.val) (fun e => st e.val) q
    have hsrc (e : K) : mid e.val =
        enc [0, (rem e.val).length + 1, w e.val, (st e.val).s.val, (q e).val]
          ((rem e.val).flatMap QGate.code ++ bits (packState (x0 e.val) (st e.val))) := by
      simp only [mid, payload, hg_eq, gateTag, gateArgs, enc, flatMap_cons, flatMap_nil,
        append_nil, append_assoc]
    have hdst (e : K) :
        simTape (w e.val) (x0 e.val) (rem e.val) (stepGate (g e.val) (st e.val)) =
        simTape (w e.val) (x0 e.val) (rem e.val) (stepGate (.H (q e)) (st e.val)) := by
      rw [hg_eq]
    simpa only [hsrc, hdst] using hrun

private theorem remaining_len {w : ℕ} (gs : List (QGate w)) (t : ℕ) :
    ((gs.drop t).flatMap QGate.code).length ≤ (gs.flatMap QGate.code).length := by
  have e := congrArg (fun l : List (QGate w) => (l.flatMap QGate.code).length)
    (List.take_append_drop t gs)
  simp only [List.flatMap_append, length_append] at e
  omega

theorem simLoop (w : ι → ℕ) (x0 : ∀ i, Bits (w i))
    (gs : ∀ i, List (QGate (w i))) (hHC : ∀ i, ∀ g ∈ gs i, IsHC g)
    (st0 : ∀ i, PState (w i)) :
    PC (fun i => simTape (w i) (x0 i) (gs i) (st0 i))
       (fun i => simTape (w i) (x0 i) [] ((gs i).foldl (fun acc g => stepGate g acc) (st0 i))) := by
  let k (i : ι) := (gs i).length
  let state (i : ι) (t : ℕ) := ((gs i).take t).foldl (fun acc g => stepGate g acc) (st0 i)
  let tape (i : ι) (t : ℕ) := simTape (w i) (x0 i) ((gs i).drop t) (state i t)
  suffices h : PC (fun i => tape i 0) (fun i => tape i (k i)) by
    simpa only [tape, state, k, List.drop_zero, List.take_zero, List.drop_length,
      List.take_length, List.foldl_nil] using h
  apply iteratePC tape k
  · intro i j hj
    have he : ((gs i).drop j).length = (k i - (j + 1)) + 1 := by
      rw [List.length_drop]; change k i - j = _; omega
    simp only [tape, simTape, enc, flatMap_cons, field, he, List.replicate_succ]
    rfl
  · intro i
    simp [tape, simTape, enc, k, field]
  · refine ⟨1, 1, fun i => ?_⟩
    simp only [tape, simTape, enc, flatMap_cons, flatMap_nil, append_nil, List.drop_zero,
      length_append, markLen, one_mul, pow_one, k]
    omega
  · refine ⟨2, 1, fun i j _ => ?_⟩
    have hr := remaining_len (gs i) j
    have hs1 : (state i j).s.val ≤ 1 := Nat.le_of_lt_succ (state i j).s.isLt
    simp only [tape, simTape, enc, flatMap_cons, flatMap_nil, append_nil, List.drop_zero,
      length_append, markLen, pow_one, List.length_drop, bits_length]
    omega
  · let v (e : Edge k) := w e.val.1
    let x1 (e : Edge k) := x0 e.val.1
    let g (e : Edge k) := (gs e.val.1)[e.val.2]'e.property
    let r (e : Edge k) := (gs e.val.1).drop (e.val.2 + 1)
    let st (e : Edge k) := state e.val.1 e.val.2
    have h0 (e : Edge k) : tape e.val.1 e.val.2 = simTape (v e) (x1 e) (g e :: r e) (st e) := by
      unfold tape
      rw [List.drop_eq_getElem_cons e.property]
    have h1 (e : Edge k) :
        tape e.val.1 (e.val.2 + 1) = simTape (v e) (x1 e) (r e) (stepGate (g e) (st e)) := by
      unfold tape state
      rw [List.take_succ_eq_append_getElem e.property, List.foldl_append]
      rfl
    simp only [h0, h1]
    exact simStep v x1 g (fun e => hHC e.val.1 (g e) (List.getElem_mem e.property)) r st

def partialDot {w : ℕ} (b x0 : Bits w) (j : ℕ) : Fin 2 :=
  ∑ i : Fin w, if i.val < j then b i * x0 i else 0

theorem partialDot_zero {w : ℕ} (b x0 : Bits w) : partialDot b x0 0 = 0 := by
  simp [partialDot]

theorem partialDot_full {w : ℕ} (b x0 : Bits w) : partialDot b x0 w = bitDot b x0 := by
  unfold partialDot bitDot
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

theorem partialDot_succ {w : ℕ} (b x0 : Bits w) (j : ℕ) (hj : j < w) :
    partialDot b x0 (j + 1) = partialDot b x0 j + b ⟨j, hj⟩ * x0 ⟨j, hj⟩ := by
  let q : Fin w := ⟨j, hj⟩
  have hsplit : ∀ i : Fin w,
      (if i.val < j + 1 then b i * x0 i else 0) =
      (if i.val < j then b i * x0 i else 0) + (if i = q then b i * x0 i else 0) := by
    intro i
    by_cases hlt : i.val < j
    · have hne : i ≠ q := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      have hlt' : i.val < j + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : i.val = j
      · have hiq : i = q := Fin.ext heq
        have hlt' : i.val < j + 1 := by omega
        rw [ite_eq_right hlt, ite_eq_left hlt', ite_eq_left hiq, zero_add]
      · have hne : i ≠ q := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ i.val < j + 1 := by omega
        simp [hlt, hnot, hne]
  unfold partialDot
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [q]

theorem dotAndReadout (w : ι → ℕ) (x0 : ∀ i, Bits (w i)) (st : ∀ i, PState (w i)) :
    PC (fun i => simTape (w i) (x0 i) [] (st i))
       (fun i => [decide ((st i).s + bitDot (st i).b (x0 i) = 1)]) := by
  let p (i : ι) := packState (x0 i) (st i)
  let acc (i : ι) (j : ℕ) := (st i).s + partialDot (st i).b (x0 i) j
  let body (i : ι) (j : ℕ) := enc [w i, (acc i j).val] (bits (p i))
  have hinit := Gap.regs 3 (fun i => [0, w i, (st i).s.val]) (fun _ => rfl)
    (fun i => bits (p i)) [Lang.read 1, Lang.read 1, Lang.read 2] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.var 1, .var 1, .var 2⟩)
  have hinit' : PC (fun i => simTape (w i) (x0 i) [] (st i))
      (fun i => field (w i) ++ body i 0) := by
    simpa only [simTape, body, acc, partialDot_zero, add_zero, length_nil, flatMap_nil, nil_append,
      map_cons, map_nil, Lang.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, enc, flatMap_cons, append_assoc] using hinit
  have hwidth : ∃ b q : ℕ, ∀ i, ∀ j < w i, (body i j).length ≤ b * (w i + (body i 0).length + 1) ^ q := by
    refine ⟨2, 1, fun i j _ => ?_⟩
    have hs : (acc i j).val ≤ 1 := Nat.le_of_lt_succ (acc i j).isLt
    simp only [body, enc, flatMap_cons, flatMap_nil, append_nil, length_append, markLen, pow_one]
    omega
  have hstep : PC (fun e : Edge w => field (w e.val.1 - e.val.2) ++ body e.val.1 e.val.2)
      (fun e => field (w e.val.1 - e.val.2) ++ body e.val.1 (e.val.2 + 1)) := by
    let r (e : Edge w) := w e.val.1 - e.val.2
    let q (e : Edge w) : Fin (w e.val.1) := ⟨e.val.2, e.property⟩
    let s (e : Edge w) := acc e.val.1 e.val.2
    let xj (e : Edge w) := x0 e.val.1 (q e)
    let bj (e : Edge w) := (st e.val.1).b (q e)
    have hdx (e : Edge w) : 3 * w e.val.1 - (q e).val = 2 * w e.val.1 + r e := by
      have := e.property; dsimp only [q, r]; omega
    have hdb (e : Edge w) : 3 * w e.val.1 - (2 * w e.val.1 + (q e).val) = r e := by
      have := e.property; dsimp only [q, r]; omega
    have r1 := Gap.regs 3 (fun e : Edge w => [r e, w e.val.1, (s e).val]) (fun _ => rfl)
      (fun e => bits (p e.val.1))
      [fun env => 2 * Lang.read 1 env + Lang.read 0 env, Lang.read 0, Lang.read 1, Lang.read 2] (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨.add (.mul (.const 2) (.var 1)) (.var 0), .var 0, .var 1, .var 2⟩)
    have f1 := fetch 3 (fun e : Edge w => [r e, w e.val.1, (s e).val]) (fun _ => rfl)
      (fun e => 3 * w e.val.1) (fun e => p e.val.1)
      (fun e => ⟨(q e).val, by have := (q e).isLt; omega⟩) (fun _ => [])
    have r2 := Gap.regs 4 (fun e : Edge w => [(xj e).val, r e, w e.val.1, (s e).val]) (fun _ => rfl)
      (fun e => bits (p e.val.1))
      [Lang.read 1, Lang.read 0, Lang.read 1, Lang.read 2, Lang.read 3] (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨.var 1, .var 0, .var 1, .var 2, .var 3⟩)
    have f2 := fetch 4 (fun e : Edge w => [(xj e).val, r e, w e.val.1, (s e).val]) (fun _ => rfl)
      (fun e => 3 * w e.val.1) (fun e => p e.val.1)
      (fun e => ⟨2 * w e.val.1 + (q e).val, by have := (q e).isLt; omega⟩) (fun _ => [])
    have r3 := Gap.regs 5 (fun e : Edge w => [(bj e).val, (xj e).val, r e, w e.val.1, (s e).val])
      (fun _ => rfl) (fun e => bits (p e.val.1))
      [Lang.read 2, Lang.read 3,
       fun env => Lang.read 4 env + Lang.read 0 env * Lang.read 1 env -
         2 * (Lang.read 4 env * (Lang.read 0 env * Lang.read 1 env))] (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨.var 2, .var 3,
          .sub (.add (.var 4) (.mul (.var 0) (.var 1)))
            (.mul (.const 2) (.mul (.var 4) (.mul (.var 0) (.var 1))))⟩)
    have h1 : PC (fun e : Edge w => field (r e) ++ body e.val.1 e.val.2)
        (fun e => field (2 * w e.val.1 + r e) ++ enc [r e, w e.val.1, (s e).val] (bits (p e.val.1))) := by
      simpa only [body, r, s, map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using r1
    have hf1 : PC (fun e : Edge w => field (2 * w e.val.1 + r e) ++
          enc [r e, w e.val.1, (s e).val] (bits (p e.val.1)))
        (fun e => enc [(xj e).val, r e, w e.val.1, (s e).val] (bits (p e.val.1))) := by
      simpa only [hdx, bits_packState_getX, xj, p, nil_append, enc, flatMap_cons, append_assoc] using f1
    have h2 : PC (fun e : Edge w => enc [(xj e).val, r e, w e.val.1, (s e).val] (bits (p e.val.1)))
        (fun e => field (r e) ++ enc [(xj e).val, r e, w e.val.1, (s e).val] (bits (p e.val.1))) := by
      simpa only [map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, append_assoc] using r2
    have hf2 : PC (fun e : Edge w => field (r e) ++
          enc [(xj e).val, r e, w e.val.1, (s e).val] (bits (p e.val.1)))
        (fun e => enc [(bj e).val, (xj e).val, r e, w e.val.1, (s e).val] (bits (p e.val.1))) := by
      simpa only [hdb, bits_packState_getB, bj, p, nil_append, enc, flatMap_cons, append_assoc] using f2
    have h3 : PC (fun e : Edge w => enc [(bj e).val, (xj e).val, r e, w e.val.1, (s e).val] (bits (p e.val.1)))
        (fun e => field (r e) ++ body e.val.1 (e.val.2 + 1)) := by
      have hacc (e : Edge w) : s e + bj e * xj e = acc e.val.1 (e.val.2 + 1) := by
        simp only [s, acc, bj, xj, q, partialDot_succ _ _ _ e.property, add_assoc]
      simpa only [body, r, map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, xor_and_nat, hacc,
        enc, flatMap_cons, append_assoc] using r3
    exact seqC (seqC (seqC (seqC h1 hf1) h2) hf2) h3
  have hloop := countDn w body hwidth hstep
  let ans (i : ι) : Fin 2 := (st i).s + bitDot (st i).b (x0 i)
  have hloop' : PC (fun i => field (w i) ++ body i 0)
      (fun i => enc [w i, (ans i).val] (bits (p i))) := by
    simpa only [body, acc, ans, partialDot_full] using hloop
  have hprep := Gap.regs 2 (fun i => [w i, (ans i).val]) (fun _ => rfl)
    (fun i => bits (p i))
    [fun e => 3 * Lang.read 0 e, Lang.read 1] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨.mul (.const 3) (.var 0), .var 1⟩)
  have hwipe := Gap.walk 1 (fun i => [(ans i).val]) (fun _ => rfl)
    (fun i => bits (p i)) (fun _ => []) (fun _ => [])
  have hempty (u : Word) : u.flatMap (fun _ => ([] : Word)) = [] := by
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hstrip : PC (fun i => enc [w i, (ans i).val] (bits (p i)))
      (fun i => field (ans i).val) := by
    have hp : PC (fun i => enc [w i, (ans i).val] (bits (p i)))
        (fun i => field (bits (p i)).length ++ ([(ans i).val].flatMap field ++ (bits (p i) ++ []))) := by
      simpa only [bits_length, map_cons, map_nil, Lang.read, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, enc, flatMap_cons, flatMap_nil,
        append_nil, append_assoc] using hprep
    have hw : PC (fun i => field (bits (p i)).length ++ ([(ans i).val].flatMap field ++ (bits (p i) ++ [])))
        (fun i => field (ans i).val) := by
      simpa only [hempty, flatMap_cons, flatMap_nil, append_nil, nil_append] using hwipe
    exact seqC hp hw
  have hfinal : PC (fun i => field (ans i).val) (fun i => [decide (ans i = 1)]) := by
    refine CondTM.by_head (fun i => field (ans i).val) _ ?_ ?_
    · let K := {i : ι // (field (ans i).val).head? = some true}
      have h1 (e : K) : ans e.val = 1 := by
        have hpos : 0 < (ans e.val).val := by
          have := e.property
          rw [← append_nil (field (ans e.val).val)] at this
          exact (fieldHead _ _).mp this
        have hlt := (ans e.val).isLt
        exact Fin.ext (by omega)
      have hsrc (e : K) : field (ans e.val).val = field 1 ++ [] := by simp [h1 e]
      have hdst (e : K) : [decide (ans e.val = 1)] = [] ++ [] ++ [true] := by simp [h1 e]
      simpa only [hsrc, hdst] using
        seqC (wipe (fun _ : K => 1) (fun _ => []))
          (CG.clean_wrap (fun _ : K => []) [] [true])
    · let K := {i : ι // (field (ans i).val).head? ≠ some true}
      have h0 (e : K) : ans e.val = 0 := by
        by_contra hne
        have hpos : 0 < (ans e.val).val := by
          have h := Fin.val_ne_of_ne hne
          change (ans e.val).val ≠ 0 at h
          omega
        apply e.property
        rw [← append_nil (field (ans e.val).val)]
        exact (fieldHead _ _).mpr hpos
      have hsrc (e : K) : field (ans e.val).val = [false] := by simp [h0 e, field]
      have hdst (e : K) : [decide (ans e.val = 1)] = [false] := by simp [h0 e]
      simpa only [hsrc, hdst] using ignoreStep (fun _ : K => [false])
  exact seqC hinit' (seqC hloop' (seqC hstrip hfinal))

theorem evalHC (F : ∀ n, Program QGate n) (hU : Uniform F QGate.code)
    (hHC : ∀ n, ∀ g ∈ (F n).gates, IsHC g) :
    PolyTransduces id (fun x => [decideHC F x]) := by
  have s0 : PC (id : Word → Word) (fun x : Word => field x.length ++ x ++ (F x.length).code QGate.code) :=
    PairSim.clean (ClassicalBridge.describe F QGate.code hU)
  have s1 : PC (fun x : Word => field x.length ++ x ++ (F x.length).code QGate.code)
      (fun x : Word => enc [x.length, (F x.length).ancillas, (F x.length).output.val,
        (F x.length).gates.length] ((F x.length).gates.flatMap QGate.code ++ x)) := by
    simpa only [id_eq, Program.code, enc, flatMap_cons, flatMap_nil, append_nil, append_assoc] using
      moveInput (id : Word → Word) (fun x : Word => (F x.length).code QGate.code)
  have s2 := reverseGates (id : Word → Word) (fun x : Word => F x.length) (fun x => hHC x.length)
  have s3 := setupSim (id : Word → Word) (fun x : Word => F x.length)
  have s4 := simLoop
    (fun x : Word => x.length + (F x.length).ancillas)
    (fun x : Word => initial x (F x.length).ancillas)
    (fun x : Word => (F x.length).gates.reverse)
    (fun x g hg => hHC x.length g (List.mem_reverse.mp hg))
    (fun x : Word => initState (F x.length).output)
  have s5 := dotAndReadout
    (fun x : Word => x.length + (F x.length).ancillas)
    (fun x : Word => initial x (F x.length).ancillas)
    (fun x : Word => evalBack (F x.length).gates (initState (F x.length).output))
  have hfold (x : Word) :
      (F x.length).gates.reverse.foldl (fun acc g => stepGate g acc) (initState (F x.length).output) =
      evalBack (F x.length).gates (initState (F x.length).output) :=
    (evalBack_eq_foldl_reverse _ _).symm
  simp only [hfold] at s4
  have hpc : PC (id : Word → Word) (fun x : Word => [decideHC F x]) :=
    seqC s0 (seqC s1 (seqC s2 (seqC s3 (seqC s4 s5))))
  obtain ⟨s, M, a, p, run⟩ := hpc
  exact ⟨s, M, a, p, fun x => forget (run x)⟩

end HCEval

end PEqualBQP.Outside.L_end_19

theorem PEqualBQP.Outside.L_end_19 :
    ∀ L : PEqualBQP.UniformLanguages.DecisionLanguage, (∃ F : ∀ n, PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate n, PEqualBQP.UniformLanguages.Uniform F PEqualBQP.UniformLanguages.QGate.code ∧ PEqualBQP.UniformLanguages.PolySize F ∧ (∀ n, ∀ g ∈ (F n).gates, (∃ q : Fin (n + (F n).ancillas), g = PEqualBQP.UniformLanguages.QGate.H q) ∨ (∃ c t : Fin (n + (F n).ancillas), g = PEqualBQP.UniformLanguages.QGate.CNOT c t)) ∧ ∀ x, (x ∈ L → (2 : ℝ) / 3 ≤ PEqualBQP.UniformLanguages.acceptance F x) ∧ (x ∉ L → PEqualBQP.UniformLanguages.acceptance F x ≤ (1 : ℝ) / 3)) → L ∈ PEqualBQP.UniformLanguages.P := by
  rintro L ⟨F, hU, _hPoly, hHC, hAcc⟩
  exact ⟨PEqualBQP.Outside.L_end_19.Heisenberg.decideHC F,
    PEqualBQP.Outside.L_end_19.HCEval.evalHC F hU hHC,
    PEqualBQP.Outside.L_end_19.Heisenberg.mem_iff_decideHC L F hHC hAcc⟩
