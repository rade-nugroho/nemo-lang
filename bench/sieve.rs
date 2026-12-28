fn count(limit: i64) -> i64 {
    let mut composite: Vec<bool> = vec![];
    for _ in 0..limit { composite.push(false); }
    let mut found = 0;
    for i in 2..limit {
        if !composite[i as usize] {
            found += 1;
            let mut j = i * i;
            while j < limit { composite[j as usize] = true; j += i; }
        }
    }
    found
}
fn main() { let mut t = 0; for _ in 0..20 { t += count(5_000_000); } println!("{t}"); }
