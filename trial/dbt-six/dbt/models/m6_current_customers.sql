select customer_id, email, country, dbt_valid_from as valid_from
from {{ ref('customers_snapshot') }}
where dbt_valid_to is null
