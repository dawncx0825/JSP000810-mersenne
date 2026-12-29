#set document(title: "The greatest prime factor of a Mersenne number", author: "Xiru An")
#set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 23mm),
  header: [#set text(size: 8.5pt, fill: rgb("#395777"))
    ERDŐS PROBLEM 977 #h(1fr) NUMBER THEORY #line(length: 100%, stroke: 0.4pt + rgb("#b5bec9"))],
  footer: context [#set text(size: 9pt, fill: rgb("#395777"))
    Xiru An #h(1fr) #counter(page).display("1 / 1", both: true)])
#set text(font: "Libertinus Serif", size: 11.4pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set text(size: 14pt, fill: rgb("#243d55"))
#let rad = math.op("rad")
#align(center)[
  #text(weight: "bold", size: 19pt)[The greatest prime factor of a Mersenne number]
  #v(4pt)
  #text(size: 12pt)[Xiru An] #h(1em) #text(size: 10pt)[29 December 2026]
]
#v(5pt)
*Abstract.* If every prime divisor of $2^n-1$ were at most $C n$, then grouping them by the multiplicative order of two would give at most $O_C(n^(5/6))$ distinct primes. The constant-multiple form of the $a b c$ theorem then rules out all sufficiently large such exponents. We give the argument with the explicit estimates used in the accompanying Lean proof.

= The question and the divisor estimate

Write $P(m)$ for the greatest prime divisor of $m>1$, and put $M_n=2^n-1$. The values of $P$ at zero and one do not affect the limit. The following is the main question in Erdős Problem 977 [1], settled by Stewart [2].

*Theorem 1.* Along the full sequence of natural numbers,
$ lim_(n -> infinity) P(M_n)/n = +infinity. $

Let $tau(n)$ count the positive divisors of $n$. We will use
$ tau(n)^3 <= 64^8 n quad (n >= 1). $
Indeed, for every nonnegative integer $a$ we have $(a+1)^3 <= 64 dot 2^a$. Check $a=0,1,2,3$ directly. For $a=3+b$ with $b>=0$,
$ 2(a+1)^3 - (a+2)^3 = b^3 + 9b^2 + 21b + 3 >= 0, $
which gives the induction step. For primes $p >= 8$, the sharper estimate
$(a+1)^3 <= (2^a)^3 <= p^a$ follows from $a+1 <= 2^a$. Multiply over the exact prime powers $p^a$ of $n$. Only primes below eight incur the factor $64$, and bounding their number by eight suffices.

= Grouping primes by order

Fix a positive integer $C$. Suppose $n>=1$ and $P(M_n) <= C n$. Put $s=floor(sqrt(n))$ and write $r$ for the number of distinct primes dividing $M_n$. Each such $p$ is odd. The order $d$ of $2$ modulo $p$ divides both $n$ and $p-1$. Let $S_d$ be the corresponding set of primes of order $d$.

For $d<=s$, each member of $S_d$ divides $2^d-1$. As the members are distinct,
$ 2^(abs(S_d)) <= product_(p in S_d) p <= 2^d-1. $
In particular $abs(S_d) <= d <= s$. For $d>s$ the integer $j=(p-1)/d$ determines $p$, and $d j <= C n < C(s+1)^2 <= d C(s+1)$. Thus the map $p mapsto j$ injects $S_d$ into the integers in $[0,C(s+1))$.

#pagebreak()
In either case $abs(S_d) <= C (s+1)$. Summing over $d ∣ n$ gives
$ r <= tau(n) C (s+1) <= B n^(5/6), quad B = 2 dot 64^8 C. $
Here we used $s+1 <= 2 sqrt(n)$ and the deliberately loose bound $tau(n) <= 64^8 n^(1/3)$.

= The radical and the limit

For a positive integer $m$ let $rad(m)$ denote the product of its distinct prime divisors. We use the constant-multiple form of $a b c$ from [3] at exponent increment one. It gives a constant $K$, increased to at least one if necessary, such that
$ c < K rad(a b c)^2 $
for all pairwise coprime positive integers with $a+b=c$. The three integers $1,M_n,2^n$ satisfy these hypotheses for every $n>=1$, since $M_n$ and $2^n$ are consecutive.

Continue to suppose $P(M_n)<=C n$ and take $n>=C$. Then every prime dividing $M_n$ is at most $n^2$. The only prime dividing $2^n$ is $2$, so
$ 2^n < K rad(M_n 2^n)^2 <= K (2 n^(2r))^2. $
Taking natural logarithms gives
$ n log 2 < log K + 2 log 2 + 4 r log n. $
Since $log n = o(n^(1/6))$, for all sufficiently large $n$ we have both
$ log n <= (log 2)/(8 B) n^(1/6) quad "and" quad log K + 2 log 2 <= 1/2 n log 2. $
The bound on $r$ now yields $4 r log n <= n (log 2)/2$, contradicting the strict inequality above. Thus $P(M_n)>C n$ eventually for each positive integer $C$. Given any real threshold, choose such a $C$ larger than that threshold. This proves Theorem 1. #h(1fr) $square.stroked$

= Formalization and references
#set text(size: 10.2pt)
The proof of `Erdos977.erdos_977` combines `JSP810.factor_count`, `JSP810.eventually_bound` and `JSP810.ratio_limit`. The library theorem [3] is itself proved in Lean. The final declaration uses only `propext`, `Classical.choice` and `Quot.sound`.

[1] #link("https://www.erdosproblems.com/977")[Erdős Problems, no. 977]. See also P. Erdős, “Some recent advances and current problems in number theory,” _Lectures on Modern Mathematics_ III (1965), 196–244.

[2] C. L. Stewart, “On divisors of Lucas and Lehmer numbers,” _Acta Mathematica_ 210 (2013), 291–314.

[3] OpenAI, #link("https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC")[Lean library for the abc theorem]. We use M. V. Prizmic’s #link("https://github.com/markprizmic1-source/openai-math-lean436/blob/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1/OAI/NumberTheory/ABC/Main.lean#L50")[Lean 4.36 port], declaration `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
